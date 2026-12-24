//! The MIR interpreter.
//!
//! Executes validated MIR directly - never the AST or HIR. Execution is
//! deterministic: values are fully evaluated in program order and no host
//! state (hash iteration, time, randomness) influences results.
//!
//! # Arithmetic semantics (M4, provisional)
//!
//! - `Int` is a 64-bit two's-complement signed integer.
//! - Addition, subtraction, multiplication, division, negation and remainder
//!   **trap** on overflow (`i64::MIN / -1` and `i64::MIN % -1` included).
//! - Division/remainder by zero traps.
//! - Trapping is a runtime error, not a panic and not wrapping.
//!
//! # Ownership
//!
//! The interpreter treats `Copy` and `Move` operands identically (a read).
//! Move semantics and drops are enforced by the future borrow checker.

use std::fmt;

use crate::diag::Span;

use super::{
    AggregateKind, BinOp, BlockId, ConstValue, FnId, LocalId, MirFn, MirProgram, Operand, Place,
    Projection, Rvalue, StatementKind, Terminator, TerminatorKind, UnOp,
    validate::ValidatedProgram,
};

#[derive(Clone, Copy, Debug)]
pub struct InterpreterConfig {
    pub max_steps: u64,
    pub max_call_depth: usize,
    pub trace: bool,
}

impl Default for InterpreterConfig {
    fn default() -> Self {
        InterpreterConfig {
            max_steps: 1_000_000,
            max_call_depth: 256,
            trace: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RuntimeErrorKind {
    DivisionByZero,
    Overflow,
    InvalidInstruction(String),
    InvalidCall(String),
    UninitializedLocal,
    StackOverflow { limit: usize },
    StepLimitExceeded { limit: u64 },
    NoEntryPoint,
}

#[derive(Clone, Debug)]
pub struct RuntimeError {
    pub kind: RuntimeErrorKind,
    pub file: Option<String>,
    pub span: Option<Span>,
}

impl RuntimeError {
    fn new(kind: RuntimeErrorKind, function: Option<&MirFn>, span: Option<Span>) -> Self {
        RuntimeError {
            kind,
            file: function.map(|function| function.file.clone()),
            span,
        }
    }
}

impl fmt::Display for RuntimeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            RuntimeErrorKind::DivisionByZero => f.write_str("division by zero"),
            RuntimeErrorKind::Overflow => f.write_str("integer overflow"),
            RuntimeErrorKind::InvalidInstruction(message) => {
                write!(f, "invalid MIR instruction: {message}")
            }
            RuntimeErrorKind::InvalidCall(message) => write!(f, "invalid function call: {message}"),
            RuntimeErrorKind::UninitializedLocal => f.write_str("read of an uninitialized local"),
            RuntimeErrorKind::StackOverflow { limit } => {
                write!(f, "call stack limit exceeded ({limit} frames)")
            }
            RuntimeErrorKind::StepLimitExceeded { limit } => {
                write!(f, "instruction limit exceeded ({limit} steps)")
            }
            RuntimeErrorKind::NoEntryPoint => f.write_str("the program has no entry point"),
        }
    }
}

/// Identifies storage managed by the interpreter: a stack frame (by its
/// unique id), one of its locals, and a projection into that local's value.
///
/// This is a safe locator, not a pointer: resolving it re-checks the frame
/// and the local, so stale references produce a controlled runtime error
/// instead of invalid memory access.
#[derive(Clone, Debug)]
pub struct RefTarget {
    pub frame: u64,
    pub local: LocalId,
    pub projection: Vec<Projection>,
}

impl PartialEq for RefTarget {
    fn eq(&self, _other: &Self) -> bool {
        // Reference identity is not observable in Quintry (there is no
        // dereference syntax yet), so reference values compare equal; the
        // storage locator exists for the runtime model and its tests.
        true
    }
}

impl Eq for RefTarget {}

/// A runtime value.
#[derive(Clone, PartialEq, Debug)]
pub enum Value {
    Int(i64),
    Bool(bool),
    Text(String),
    Unit,
    Tuple(Vec<Value>),
    Struct(Vec<Value>),
    Enum {
        variant: u32,
        fields: Vec<Value>,
    },
    Fn(FnId),
    /// A reference to interpreter-managed storage. Its target is not part of
    /// value equality (see [`RefTarget`]).
    Ref {
        mutable: bool,
        target: RefTarget,
    },
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Int(value) => write!(f, "{value}"),
            Value::Bool(value) => write!(f, "{value}"),
            Value::Text(value) => write!(f, "{value}"),
            Value::Unit => f.write_str("()"),
            Value::Tuple(elems) => {
                f.write_str("(")?;
                for (index, elem) in elems.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{elem}")?;
                }
                f.write_str(")")
            }
            Value::Struct(fields) => {
                f.write_str("{")?;
                for (index, field) in fields.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{field}")?;
                }
                f.write_str("}")
            }
            Value::Enum { variant, fields } => {
                write!(f, "#{variant}")?;
                if !fields.is_empty() {
                    f.write_str("(")?;
                    for (index, field) in fields.iter().enumerate() {
                        if index > 0 {
                            f.write_str(", ")?;
                        }
                        write!(f, "{field}")?;
                    }
                    f.write_str(")")?;
                }
                Ok(())
            }
            Value::Fn(id) => write!(f, "fn{}", id.0),
            Value::Ref { mutable, .. } => f.write_str(if *mutable { "&mut _" } else { "&_" }),
        }
    }
}

#[derive(Clone, Debug)]
pub struct ExecutionResult {
    pub value: Result<Value, RuntimeError>,
    pub steps: u64,
    pub trace: Vec<String>,
}

pub fn interpret(program: ValidatedProgram<'_>, config: InterpreterConfig) -> ExecutionResult {
    let mut interpreter = Interpreter {
        program: program.program(),
        config,
        steps: 0,
        stack: Vec::new(),
        trace: Vec::new(),
        next_frame_id: 0,
    };
    let value = interpreter.execute();
    ExecutionResult {
        value,
        steps: interpreter.steps,
        trace: interpreter.trace,
    }
}

struct Frame {
    /// Unique for the lifetime of the interpreter; never reused, so a stale
    /// reference can be detected instead of silently aliasing a new frame.
    id: u64,
    fn_id: FnId,
    /// `None` means uninitialized.
    locals: Vec<Option<Value>>,
    block: BlockId,
    statement: usize,
    /// Place in the *caller* frame receiving this call's result.
    return_dest: Option<Place>,
}

struct Interpreter<'a> {
    program: &'a MirProgram,
    config: InterpreterConfig,
    steps: u64,
    stack: Vec<Frame>,
    trace: Vec<String>,
    next_frame_id: u64,
}

impl Interpreter<'_> {
    fn execute(&mut self) -> Result<Value, RuntimeError> {
        let Some(entry) = self.program.entry else {
            return Err(RuntimeError {
                kind: RuntimeErrorKind::NoEntryPoint,
                file: None,
                span: None,
            });
        };
        let entry_fn = &self.program.functions[entry.0 as usize];
        self.push_frame(entry, Vec::new(), None)
            .map_err(|kind| RuntimeError::new(kind, Some(entry_fn), Some(entry_fn.span)))?;

        loop {
            let program = self.program;
            let frame = self.stack.last().expect("frame pushed above");
            let fn_id = frame.fn_id;
            let block_id = frame.block;
            let statement_index = frame.statement;
            let function = &program.functions[fn_id.0 as usize];
            let block = &function.blocks[block_id.0 as usize];

            if statement_index < block.statements.len() {
                let statement = &block.statements[statement_index];
                self.stack.last_mut().expect("frame exists").statement += 1;
                self.steps += 1;
                if self.steps > self.config.max_steps {
                    return Err(RuntimeError::new(
                        RuntimeErrorKind::StepLimitExceeded {
                            limit: self.config.max_steps,
                        },
                        Some(function),
                        Some(statement.span),
                    ));
                }
                if self.config.trace {
                    self.trace.push(format!(
                        "[fn {}][block {}] {}",
                        function.name,
                        block_id.0,
                        program.statement_text(statement)
                    ));
                }
                self.execute_statement(function, statement)?;
            } else {
                let terminator = &block.terminator;
                self.steps += 1;
                if self.steps > self.config.max_steps {
                    return Err(RuntimeError::new(
                        RuntimeErrorKind::StepLimitExceeded {
                            limit: self.config.max_steps,
                        },
                        Some(function),
                        Some(terminator.span),
                    ));
                }
                if self.config.trace {
                    self.trace.push(format!(
                        "[fn {}][block {}] {}",
                        function.name,
                        block_id.0,
                        program.terminator_text(terminator)
                    ));
                }
                if let Some(value) = self.execute_terminator(function, terminator)? {
                    return Ok(value);
                }
            }
        }
    }

    fn execute_statement(
        &mut self,
        function: &MirFn,
        statement: &super::Statement,
    ) -> Result<(), RuntimeError> {
        if let StatementKind::Print { value, newline } = &statement.kind {
            let value = self.eval_operand(function, value, statement.span)?;
            match value {
                Value::Int(number) => {
                    if *newline {
                        println!("{number}");
                    } else {
                        print!("{number}");
                    }
                }
                Value::Bool(flag) => {
                    if *newline {
                        println!("{flag}");
                    } else {
                        print!("{flag}");
                    }
                }
                Value::Text(text) => {
                    if *newline {
                        println!("{text}");
                    } else {
                        print!("{text}");
                    }
                }
                other => {
                    return Err(RuntimeError::new(
                        RuntimeErrorKind::InvalidInstruction(format!("cannot print `{other}`")),
                        Some(function),
                        Some(statement.span),
                    ));
                }
            }
            return Ok(());
        }
        let StatementKind::Assign(place, rvalue) = &statement.kind else {
            unreachable!("print statements return above")
        };
        if let Rvalue::Call { callee, args } = rvalue {
            let callee_value = self.eval_operand(function, callee, statement.span)?;
            let fn_id = match callee_value {
                Value::Fn(id) => id,
                other => {
                    return Err(RuntimeError::new(
                        RuntimeErrorKind::InvalidCall(format!("callee evaluated to `{other}`")),
                        Some(function),
                        Some(statement.span),
                    ));
                }
            };
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                values.push(self.eval_operand(function, arg, statement.span)?);
            }
            if self.config.trace {
                let rendered = values
                    .iter()
                    .map(|value| value.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                let name = &self.program.functions[fn_id.0 as usize].name;
                self.trace.push(format!("[call] fn {name}({rendered})"));
            }
            return self
                .push_frame(fn_id, values, Some(place.clone()))
                .map_err(|kind| RuntimeError::new(kind, Some(function), Some(statement.span)));
        }
        let value = self.eval_rvalue(function, rvalue, statement.span)?;
        self.write_place(place, value)
            .map_err(|kind| RuntimeError::new(kind, Some(function), Some(statement.span)))
    }

    fn execute_terminator(
        &mut self,
        function: &MirFn,
        terminator: &Terminator,
    ) -> Result<Option<Value>, RuntimeError> {
        match &terminator.kind {
            TerminatorKind::Return(operand) => {
                let value = match operand {
                    Some(operand) => self.eval_operand(function, operand, terminator.span)?,
                    None => Value::Unit,
                };
                if self.config.trace {
                    self.trace.push(format!("[return] {value}"));
                }
                let frame = self.stack.pop().expect("frame exists");
                if self.stack.is_empty() {
                    Ok(Some(value))
                } else {
                    if let Some(dest) = &frame.return_dest {
                        self.write_place(dest, value).map_err(|kind| {
                            RuntimeError::new(kind, Some(function), Some(terminator.span))
                        })?;
                    }
                    Ok(None)
                }
            }
            TerminatorKind::Goto(target) => {
                let frame = self.stack.last_mut().expect("frame exists");
                frame.block = *target;
                frame.statement = 0;
                Ok(None)
            }
            TerminatorKind::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let value = self.eval_operand(function, cond, terminator.span)?;
                let decision = match value {
                    Value::Bool(decision) => decision,
                    other => {
                        return Err(RuntimeError::new(
                            RuntimeErrorKind::InvalidInstruction(format!(
                                "branch condition is `{other}`, expected `Bool`"
                            )),
                            Some(function),
                            Some(terminator.span),
                        ));
                    }
                };
                let target = if decision { *then_block } else { *else_block };
                if self.config.trace {
                    self.trace.push(format!("[branch] took block {}", target.0));
                }
                let frame = self.stack.last_mut().expect("frame exists");
                frame.block = target;
                frame.statement = 0;
                Ok(None)
            }
            TerminatorKind::Unreachable => Err(RuntimeError::new(
                RuntimeErrorKind::InvalidInstruction("reached an `unreachable` block".to_string()),
                Some(function),
                Some(terminator.span),
            )),
            TerminatorKind::Trap => Err(RuntimeError::new(
                RuntimeErrorKind::InvalidInstruction("executed a `trap` terminator".to_string()),
                Some(function),
                Some(terminator.span),
            )),
        }
    }

    fn push_frame(
        &mut self,
        fn_id: FnId,
        args: Vec<Value>,
        return_dest: Option<Place>,
    ) -> Result<(), RuntimeErrorKind> {
        if self.stack.len() >= self.config.max_call_depth {
            return Err(RuntimeErrorKind::StackOverflow {
                limit: self.config.max_call_depth,
            });
        }
        let function = &self.program.functions[fn_id.0 as usize];
        if args.len() != function.params.len() {
            return Err(RuntimeErrorKind::InvalidCall(format!(
                "fn {} expects {} argument(s), got {}",
                function.name,
                function.params.len(),
                args.len()
            )));
        }
        let mut locals = vec![None; function.locals.len()];
        for (param, arg) in function.params.iter().zip(args) {
            locals[param.0 as usize] = Some(arg);
        }
        let id = self.next_frame_id;
        self.next_frame_id += 1;
        self.stack.push(Frame {
            id,
            fn_id,
            locals,
            block: BlockId(0),
            statement: 0,
            return_dest,
        });
        Ok(())
    }

    /// Resolves a reference to the value currently stored at its target.
    ///
    /// This is the runtime primitive a future dereference operator would use;
    /// the grammar has no dereference yet, so it is exercised by tests.
    #[allow(dead_code)] // used by tests; no dereference syntax exists yet
    pub fn read_through(&self, reference: &Value) -> Result<Value, RuntimeError> {
        match reference {
            Value::Ref { target, .. } => self.resolve_target(target),
            other => Err(RuntimeError {
                kind: RuntimeErrorKind::InvalidInstruction(format!(
                    "cannot dereference `{other}`: not a reference"
                )),
                file: None,
                span: None,
            }),
        }
    }

    /// Writes through a mutable reference to its target storage.
    ///
    /// The static type system is the authority on borrow legality; the runtime
    /// re-checks the reference tag and that the target still exists, so invalid
    /// access is a controlled error rather than a panic.
    #[allow(dead_code)] // used by tests; no dereference syntax exists yet
    pub fn write_through(&mut self, reference: &Value, value: Value) -> Result<(), RuntimeError> {
        let (mutable, frame_id, local, projection) = match reference {
            Value::Ref { mutable, target } => (
                *mutable,
                target.frame,
                target.local,
                target.projection.clone(),
            ),
            other => {
                return Err(RuntimeError {
                    kind: RuntimeErrorKind::InvalidInstruction(format!(
                        "cannot write through `{other}`: not a reference"
                    )),
                    file: None,
                    span: None,
                });
            }
        };
        if !mutable {
            return Err(RuntimeError {
                kind: RuntimeErrorKind::InvalidInstruction(
                    "cannot write through a shared reference".to_string(),
                ),
                file: None,
                span: None,
            });
        }
        let frame_index = self
            .stack
            .iter()
            .position(|frame| frame.id == frame_id)
            .ok_or_else(dangling_reference)?;
        let slot = self.stack[frame_index]
            .locals
            .get_mut(local.0 as usize)
            .ok_or_else(dangling_reference)?;
        let Some(mut current) = slot.as_mut() else {
            return Err(RuntimeError {
                kind: RuntimeErrorKind::InvalidInstruction(
                    "dereference of uninitialized storage".to_string(),
                ),
                file: None,
                span: None,
            });
        };
        for projection in &projection {
            current = project_mut(current, projection).map_err(|kind| RuntimeError {
                kind,
                file: None,
                span: None,
            })?;
        }
        *current = value;
        Ok(())
    }

    #[allow(dead_code)] // reached through read_through/write_through
    fn resolve_target(&self, target: &RefTarget) -> Result<Value, RuntimeError> {
        let frame = self
            .stack
            .iter()
            .find(|frame| frame.id == target.frame)
            .ok_or_else(dangling_reference)?;
        let mut value = frame
            .locals
            .get(target.local.0 as usize)
            .and_then(|slot| slot.as_ref())
            .ok_or_else(|| RuntimeError {
                kind: RuntimeErrorKind::InvalidInstruction(
                    "dereference of uninitialized storage".to_string(),
                ),
                file: None,
                span: None,
            })?;
        for projection in &target.projection {
            value = project(value, projection).map_err(|kind| RuntimeError {
                kind,
                file: None,
                span: None,
            })?;
        }
        Ok(value.clone())
    }

    /// Resolves a MIR place to a concrete storage location, following
    /// dereferences across stack frames. Returns the frame index, local and
    /// remaining field/downcast projections.
    fn resolve_location(
        &self,
        place: &Place,
    ) -> Result<(usize, LocalId, Vec<Projection>), RuntimeErrorKind> {
        let mut frame_index = self.stack.len() - 1;
        let mut local = place.local;
        let mut projections = place.projection.clone();
        let mut steps = 0usize;
        loop {
            steps += 1;
            if steps > 1000 {
                return Err(RuntimeErrorKind::InvalidInstruction(
                    "dereference chain is too long".to_string(),
                ));
            }
            let Some(deref_index) = projections
                .iter()
                .position(|projection| matches!(projection, Projection::Deref))
            else {
                return Ok((frame_index, local, projections));
            };
            let value = self.read_location(frame_index, local, &projections[..deref_index])?;
            let Value::Ref { target, .. } = value else {
                return Err(RuntimeErrorKind::InvalidInstruction(
                    "dereference of a non-reference value".to_string(),
                ));
            };
            let Some(target_frame) = self.stack.iter().position(|frame| frame.id == target.frame)
            else {
                return Err(RuntimeErrorKind::InvalidInstruction(
                    "reference to storage that no longer exists".to_string(),
                ));
            };
            let mut next = target.projection.clone();
            next.extend_from_slice(&projections[deref_index + 1..]);
            frame_index = target_frame;
            local = target.local;
            projections = next;
        }
    }

    fn read_location(
        &self,
        frame_index: usize,
        local: LocalId,
        projections: &[Projection],
    ) -> Result<Value, RuntimeErrorKind> {
        let Some(slot) = self.stack[frame_index]
            .locals
            .get(local.0 as usize)
            .and_then(|slot| slot.as_ref())
        else {
            return Err(RuntimeErrorKind::UninitializedLocal);
        };
        let mut value = slot;
        for projection in projections {
            value = project(value, projection)?;
        }
        Ok(value.clone())
    }

    fn read_place(&self, place: &Place) -> Result<Value, RuntimeErrorKind> {
        let (frame_index, local, projections) = self.resolve_location(place)?;
        self.read_location(frame_index, local, &projections)
    }

    fn write_place(&mut self, place: &Place, value: Value) -> Result<(), RuntimeErrorKind> {
        let (frame_index, local, projections) = self.resolve_location(place)?;
        let Some(slot) = self.stack[frame_index].locals.get_mut(local.0 as usize) else {
            return Err(RuntimeErrorKind::InvalidInstruction(format!(
                "unknown local _{}",
                local.0
            )));
        };
        if projections.is_empty() {
            *slot = Some(value);
            return Ok(());
        }
        let Some(mut current) = slot.as_mut() else {
            return Err(RuntimeErrorKind::UninitializedLocal);
        };
        for projection in &projections {
            current = project_mut(current, projection)?;
        }
        *current = value;
        Ok(())
    }

    fn eval_operand(
        &mut self,
        function: &MirFn,
        operand: &Operand,
        span: Span,
    ) -> Result<Value, RuntimeError> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self
                .read_place(place)
                .map_err(|kind| RuntimeError::new(kind, Some(function), Some(span))),
            Operand::Const(value) => Ok(const_value(value)),
        }
    }

    fn eval_rvalue(
        &mut self,
        function: &MirFn,
        rvalue: &Rvalue,
        span: Span,
    ) -> Result<Value, RuntimeError> {
        match rvalue {
            Rvalue::Use(operand) => self.eval_operand(function, operand, span),
            Rvalue::Binary(op, lhs, rhs) => {
                let left = self.eval_operand(function, lhs, span)?;
                let right = self.eval_operand(function, rhs, span)?;
                eval_binary(*op, left, right)
                    .map_err(|kind| RuntimeError::new(kind, Some(function), Some(span)))
            }
            Rvalue::Unary(op, operand) => {
                let value = self.eval_operand(function, operand, span)?;
                eval_unary(*op, value)
                    .map_err(|kind| RuntimeError::new(kind, Some(function), Some(span)))
            }
            Rvalue::Aggregate(kind, operands) => {
                let mut values = Vec::with_capacity(operands.len());
                for operand in operands {
                    values.push(self.eval_operand(function, operand, span)?);
                }
                Ok(match kind {
                    AggregateKind::Tuple => Value::Tuple(values),
                    AggregateKind::Struct { .. } => Value::Struct(values),
                    AggregateKind::Enum { variant, .. } => Value::Enum {
                        variant: *variant,
                        fields: values,
                    },
                })
            }
            Rvalue::Ref { mutable, place } => {
                let frame = self.stack.last().expect("frame exists").id;
                Ok(Value::Ref {
                    mutable: *mutable,
                    target: RefTarget {
                        frame,
                        local: place.local,
                        projection: place.projection.clone(),
                    },
                })
            }
            Rvalue::Call { .. } => unreachable!("calls are handled in execute_statement"),
            Rvalue::Input => {
                let mut line = String::new();
                match std::io::stdin().read_line(&mut line) {
                    // EOF yields empty text; the newline is not part of it.
                    Ok(_) => {
                        while line.ends_with('\n') || line.ends_with('\r') {
                            line.pop();
                        }
                        Ok(Value::Text(line))
                    }
                    Err(error) => Err(RuntimeError::new(
                        RuntimeErrorKind::InvalidInstruction(format!("cannot read input: {error}")),
                        Some(function),
                        Some(span),
                    )),
                }
            }
            Rvalue::ToText(operand) => {
                let value = self.eval_operand(function, operand, span)?;
                Ok(match value {
                    Value::Int(number) => Value::Text(number.to_string()),
                    Value::Bool(flag) => Value::Text(flag.to_string()),
                    Value::Text(text) => Value::Text(text),
                    other => {
                        return Err(RuntimeError::new(
                            RuntimeErrorKind::InvalidInstruction(format!(
                                "cannot render `{other}` as text"
                            )),
                            Some(function),
                            Some(span),
                        ));
                    }
                })
            }
            Rvalue::Discriminant(place) => {
                let value = self
                    .read_place(place)
                    .map_err(|kind| RuntimeError::new(kind, Some(function), Some(span)))?;
                match value {
                    Value::Enum { variant, .. } => Ok(Value::Int(i64::from(variant))),
                    other => Err(RuntimeError::new(
                        RuntimeErrorKind::InvalidInstruction(format!(
                            "`discriminant` requires an enum value, found `{other}`"
                        )),
                        Some(function),
                        Some(span),
                    )),
                }
            }
        }
    }
}

#[allow(dead_code)] // used through the reference accessors
fn dangling_reference() -> RuntimeError {
    RuntimeError {
        kind: RuntimeErrorKind::InvalidInstruction(
            "reference to storage that no longer exists".to_string(),
        ),
        file: None,
        span: None,
    }
}

fn const_value(value: &ConstValue) -> Value {
    match value {
        ConstValue::Int(value) => Value::Int(*value),
        ConstValue::Bool(value) => Value::Bool(*value),
        ConstValue::Text(value) => Value::Text(value.clone()),
        ConstValue::Unit => Value::Unit,
        ConstValue::Fn(id) => Value::Fn(*id),
    }
}

fn project<'v>(value: &'v Value, projection: &Projection) -> Result<&'v Value, RuntimeErrorKind> {
    match (value, projection) {
        (Value::Tuple(fields), Projection::Field(index))
        | (Value::Struct(fields), Projection::Field(index))
        | (Value::Enum { fields, .. }, Projection::Field(index)) => {
            fields.get(*index as usize).ok_or_else(|| {
                RuntimeErrorKind::InvalidInstruction(format!(
                    "field index {index} is out of bounds"
                ))
            })
        }
        (Value::Enum { variant, .. }, Projection::Downcast(index)) => {
            if variant == index {
                Ok(value)
            } else {
                Err(RuntimeErrorKind::InvalidInstruction(format!(
                    "downcast to variant {index}, but the value is variant {variant}"
                )))
            }
        }
        (other, Projection::Field(index)) => Err(RuntimeErrorKind::InvalidInstruction(format!(
            "cannot project field {index} from `{other}`"
        ))),
        (other, Projection::Downcast(index)) => Err(RuntimeErrorKind::InvalidInstruction(format!(
            "cannot downcast `{other}` to variant {index}"
        ))),
        (_, Projection::Deref) => Err(RuntimeErrorKind::InvalidInstruction(
            "unresolved dereference projection".to_string(),
        )),
    }
}

fn project_mut<'v>(
    value: &'v mut Value,
    projection: &Projection,
) -> Result<&'v mut Value, RuntimeErrorKind> {
    match projection {
        Projection::Field(index) => match value {
            Value::Tuple(fields) | Value::Struct(fields) | Value::Enum { fields, .. } => {
                fields.get_mut(*index as usize).ok_or_else(|| {
                    RuntimeErrorKind::InvalidInstruction(format!(
                        "field index {index} is out of bounds"
                    ))
                })
            }
            other => Err(RuntimeErrorKind::InvalidInstruction(format!(
                "cannot project field {index} from `{other}`"
            ))),
        },
        Projection::Downcast(index) => {
            let mismatch = match &*value {
                Value::Enum { variant, .. } => {
                    if variant == index {
                        None
                    } else {
                        Some(format!(
                            "downcast to variant {index}, but the value is variant {variant}"
                        ))
                    }
                }
                other => Some(format!("cannot downcast `{other}` to variant {index}")),
            };
            match mismatch {
                None => Ok(value),
                Some(message) => Err(RuntimeErrorKind::InvalidInstruction(message)),
            }
        }
        Projection::Deref => Err(RuntimeErrorKind::InvalidInstruction(
            "unresolved dereference projection".to_string(),
        )),
    }
}

fn eval_binary(op: BinOp, left: Value, right: Value) -> Result<Value, RuntimeErrorKind> {
    use BinOp::*;
    match (op, left, right) {
        (Add, Value::Int(a), Value::Int(b)) => a
            .checked_add(b)
            .map(Value::Int)
            .ok_or(RuntimeErrorKind::Overflow),
        (Sub, Value::Int(a), Value::Int(b)) => a
            .checked_sub(b)
            .map(Value::Int)
            .ok_or(RuntimeErrorKind::Overflow),
        (Mul, Value::Int(a), Value::Int(b)) => a
            .checked_mul(b)
            .map(Value::Int)
            .ok_or(RuntimeErrorKind::Overflow),
        (Div, Value::Int(a), Value::Int(b)) => {
            if b == 0 {
                Err(RuntimeErrorKind::DivisionByZero)
            } else {
                a.checked_div(b)
                    .map(Value::Int)
                    .ok_or(RuntimeErrorKind::Overflow)
            }
        }
        (Rem, Value::Int(a), Value::Int(b)) => {
            if b == 0 {
                Err(RuntimeErrorKind::DivisionByZero)
            } else {
                a.checked_rem(b)
                    .map(Value::Int)
                    .ok_or(RuntimeErrorKind::Overflow)
            }
        }
        (Add, Value::Text(a), Value::Text(b)) => {
            let mut result = a;
            result.push_str(&b);
            Ok(Value::Text(result))
        }
        (Eq, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a == b)),
        (Eq, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a == b)),
        (Eq, Value::Text(a), Value::Text(b)) => Ok(Value::Bool(a == b)),
        (Ne, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a != b)),
        (Ne, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a != b)),
        (Ne, Value::Text(a), Value::Text(b)) => Ok(Value::Bool(a != b)),
        (Lt, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a < b)),
        (Le, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a <= b)),
        (Gt, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a > b)),
        (Ge, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a >= b)),
        (And, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a && b)),
        (Or, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a || b)),
        (op, left, right) => Err(RuntimeErrorKind::InvalidInstruction(format!(
            "`{}` cannot be applied to `{left}` and `{right}`",
            op.symbol()
        ))),
    }
}

fn eval_unary(op: UnOp, value: Value) -> Result<Value, RuntimeErrorKind> {
    match (op, value) {
        (UnOp::Neg, Value::Int(value)) => value
            .checked_neg()
            .map(Value::Int)
            .ok_or(RuntimeErrorKind::Overflow),
        (UnOp::Not, Value::Bool(value)) => Ok(Value::Bool(!value)),
        (op, value) => Err(RuntimeErrorKind::InvalidInstruction(format!(
            "`{}` cannot be applied to `{value}`",
            op.symbol()
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::validate::validate;
    use crate::test_support::compile_to_mir;

    fn run_with(src: &str, config: InterpreterConfig) -> ExecutionResult {
        let program = compile_to_mir(src);
        let validated = validate(&program).expect("valid MIR");
        interpret(validated, config)
    }

    fn run(src: &str) -> Result<Value, RuntimeError> {
        run_with(src, InterpreterConfig::default()).value
    }

    fn int(src: &str) -> i64 {
        match run(src).expect("runtime success") {
            Value::Int(value) => value,
            other => panic!("expected Int, got {other}"),
        }
    }

    #[test]
    fn arithmetic() {
        assert_eq!(int("fn main() -> Int { 2 + 3 * 4 }"), 14);
        assert_eq!(int("fn main() -> Int { (2 + 3) * 4 }"), 20);
        assert_eq!(int("fn main() -> Int { 7 / 2 }"), 3);
        assert_eq!(int("fn main() -> Int { 7 % 2 }"), 1);
        assert_eq!(int("fn main() -> Int { -5 + 2 }"), -3);
    }

    #[test]
    fn boolean_logic() {
        assert_eq!(
            run("fn main() -> Bool { true && !false }").unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            run("fn main() -> Bool { false || true }").unwrap(),
            Value::Bool(true)
        );
    }

    #[test]
    fn comparisons() {
        assert_eq!(
            run("fn main() -> Bool { 3 < 4 }").unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            run("fn main() -> Bool { 3 == 4 }").unwrap(),
            Value::Bool(false)
        );
        assert_eq!(
            run("fn main() -> Bool { 3 >= 3 }").unwrap(),
            Value::Bool(true)
        );
    }

    #[test]
    fn function_calls() {
        assert_eq!(
            int("fn add(a: Int, b: Int) -> Int { a + b } fn main() -> Int { add(2, 3) }"),
            5
        );
    }

    #[test]
    fn nested_calls() {
        assert_eq!(
            int(
                "fn f(x: Int) -> Int { x * 2 } fn g(x: Int) -> Int { f(x) + 1 } \
                 fn main() -> Int { g(5) }"
            ),
            11
        );
    }

    #[test]
    fn recursion() {
        assert_eq!(
            int(
                "fn fib(n: Int) -> Int { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } } \
                 fn main() -> Int { fib(10) }"
            ),
            55
        );
    }

    #[test]
    fn early_return() {
        assert_eq!(
            int("fn f(x: Int) -> Int { if x > 0 { return 1; }; 2 } \
                 fn main() -> Int { f(1) + f(-1) }"),
            3
        );
    }

    #[test]
    fn conditional_branches() {
        assert_eq!(int("fn main() -> Int { if true { 1 } else { 2 } }"), 1);
        assert_eq!(int("fn main() -> Int { if false { 1 } else { 2 } }"), 2);
        assert_eq!(int("fn main() -> Int { if false { 1; }; 3 }"), 3);
    }

    #[test]
    fn while_loop_with_break() {
        // Assignment is not part of the v0.1 grammar, so loops are tested
        // through control flow rather than accumulators.
        assert_eq!(
            int("fn main() -> Int { let mut i = 0; while i < 3 { break; }; 7 }"),
            7
        );
        assert_eq!(int("fn main() -> Int { while false { }; 5 }"), 5);
    }

    #[test]
    fn text_values() {
        assert_eq!(
            run("fn main() -> Text { \"héllo → 世界\" }").unwrap(),
            Value::Text("héllo → 世界".to_string())
        );
        assert_eq!(
            run("fn main() -> Text { \"\" }").unwrap(),
            Value::Text(String::new())
        );
        assert_eq!(
            run("fn identity(t: Text) -> Text { t } fn main() -> Text { identity(\"x\") }")
                .unwrap(),
            Value::Text("x".to_string())
        );
        assert_eq!(
            run("fn main() -> Text { \"a\" + \"b\" + \"c\" }").unwrap(),
            Value::Text("abc".to_string())
        );
    }

    #[test]
    fn text_equality() {
        assert_eq!(
            run("fn main() -> Bool { \"abc\" == \"abc\" }").unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            run("fn main() -> Bool { \"abc\" != \"abd\" }").unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            run("fn main() -> Bool { \"abc\" == \"abd\" }").unwrap(),
            Value::Bool(false)
        );
    }

    #[test]
    fn text_moves_and_partial_moves() {
        assert_eq!(
            run("struct S { t: Text, n: Int } \
                 fn main() -> Text { let s = S { t: \"payload\", n: 2 }; let n = s.n; s.t }")
            .unwrap(),
            Value::Text("payload".to_string())
        );
    }

    #[test]
    fn print_returns_unit_and_continues() {
        assert_eq!(
            run("fn main() -> Int { print(1); println(true); 7 }").unwrap(),
            Value::Int(7)
        );
    }

    #[test]
    fn for_loop_ranges() {
        assert_eq!(
            int("fn main() -> Int { let mut sum = 0; for i in 0..5 { sum += i; }; sum }"),
            10
        );
        assert_eq!(
            int("fn main() -> Int { let mut sum = 0; for i in 0..=5 { sum += i; }; sum }"),
            15
        );
        // Empty ranges run zero times.
        assert_eq!(
            int("fn main() -> Int { let mut sum = 0; for i in 3..3 { sum += i; }; sum }"),
            0
        );
        // The end bound is evaluated exactly once.
        assert_eq!(
            int("fn main() -> Int { let mut n = 3; let mut count = 0; \
                 for i in 0..n { n -= 1; count += 1; }; count }"),
            3
        );
    }

    #[test]
    fn for_loop_at_int_max_does_not_overflow() {
        // The last iteration must not increment past `Int::MAX`.
        assert_eq!(
            int("fn main() -> Int { let mut n = 0; \
                 for i in 9223372036854775806..=9223372036854775807 { n += 1; }; n }"),
            2
        );
    }

    #[test]
    fn for_loop_break_and_continue() {
        assert_eq!(
            int("fn main() -> Int { let mut sum = 0; \
                 for i in 0..10 { if i == 2 { continue; }; if i == 5 { break; }; sum += i; }; sum }"),
            8
        );
        // `continue` still runs the increment, so the loop terminates.
        assert_eq!(
            int("fn main() -> Int { for i in 0..3 { continue; }; 7 }"),
            7
        );
    }

    #[test]
    fn loop_with_break() {
        assert_eq!(
            int("fn main() -> Int { let mut i = 0; loop { i += 1; if i == 3 { break; }; }; i }"),
            3
        );
    }

    #[test]
    fn compound_assignment_operators() {
        assert_eq!(
            int("fn main() -> Int { let mut x = 10; x += 5; x -= 3; x *= 2; x /= 4; x %= 4; x }"),
            2
        );
    }

    #[test]
    fn if_let_and_while_let() {
        assert_eq!(
            int("enum O { S(Int), N } \
                 fn main() -> Int { let mut o = O::S(3); let mut total = 0; \
                 while let O::S(n) = o { total += n; o = O::N; }; \
                 if let O::S(n) = o { total += n; } else { total += 10; }; total }"),
            13
        );
    }

    #[test]
    fn struct_values() {
        assert_eq!(
            int("struct P { x: Int, y: Int } \
                 fn main() -> Int { let p = P { x: 1, y: 2 }; p.x + p.y }"),
            3
        );
    }

    #[test]
    fn enum_values() {
        let value = run("enum Color { Red, Rgb(Int, Int, Int) } \
             fn main() -> Color { Color::Rgb(1, 2, 3) }")
        .unwrap();
        match value {
            Value::Enum { variant, fields } => {
                assert_eq!(variant, 1);
                assert_eq!(fields.len(), 3);
            }
            other => panic!("expected enum, got {other}"),
        }
    }

    #[test]
    fn const_values() {
        assert_eq!(int("const A: Int = 5; fn main() -> Int { A + 1 }"), 6);
    }

    #[test]
    fn function_values() {
        assert_eq!(
            int(
                "fn add(a: Int, b: Int) -> Int { a + b } fn main() -> Int { let f = add; f(1, 2) }"
            ),
            3
        );
    }

    #[test]
    fn unit_function() {
        assert_eq!(run("fn main() { }").unwrap(), Value::Unit);
    }

    #[test]
    fn division_by_zero_is_a_runtime_error() {
        let error = run("fn main() -> Int { 1 / 0 }").unwrap_err();
        assert_eq!(error.kind, RuntimeErrorKind::DivisionByZero);
        assert!(error.span.is_some());
        assert_eq!(error.file.as_deref(), Some("main.q"));
    }

    #[test]
    fn overflow_is_a_runtime_error() {
        let error = run("fn main() -> Int { 9223372036854775807 + 1 }").unwrap_err();
        assert_eq!(error.kind, RuntimeErrorKind::Overflow);
    }

    #[test]
    fn step_limit_is_enforced() {
        let result = run_with(
            "fn main() { while true { } }",
            InterpreterConfig {
                max_steps: 100,
                ..InterpreterConfig::default()
            },
        );
        assert!(matches!(
            result.value.unwrap_err().kind,
            RuntimeErrorKind::StepLimitExceeded { limit: 100 }
        ));
    }

    #[test]
    fn call_depth_limit_is_enforced() {
        let result = run_with(
            "fn f(n: Int) -> Int { f(n + 1) } fn main() -> Int { f(0) }",
            InterpreterConfig {
                max_steps: 100_000,
                max_call_depth: 16,
                trace: false,
            },
        );
        assert!(matches!(
            result.value.unwrap_err().kind,
            RuntimeErrorKind::StackOverflow { limit: 16 }
        ));
    }

    #[test]
    fn tracing_is_off_by_default() {
        let result = run_with("fn main() -> Int { 1 + 2 }", InterpreterConfig::default());
        assert!(result.trace.is_empty());
    }

    #[test]
    fn tracing_records_execution() {
        let result = run_with(
            "fn main() -> Int { 1 + 2 }",
            InterpreterConfig {
                trace: true,
                ..InterpreterConfig::default()
            },
        );
        assert!(!result.trace.is_empty());
        assert!(
            result
                .trace
                .iter()
                .any(|line| line.starts_with("[fn main]"))
        );
        assert!(result.trace.iter().any(|line| line.contains("[return] 3")));
    }

    #[test]
    fn execution_is_deterministic() {
        let src = "fn fib(n: Int) -> Int { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } } \
                   fn main() -> Int { fib(8) }";
        let first = run(src).unwrap();
        let second = run(src).unwrap();
        assert_eq!(first, second);
    }

    #[test]
    fn match_int_patterns() {
        assert_eq!(
            int(
                "fn pick(x: Int) -> Int { match x { 0 => 10, 1 => 20, _ => 30 } } \
                 fn main() -> Int { pick(1) + pick(5) }"
            ),
            50
        );
    }

    #[test]
    fn match_bool_patterns() {
        assert_eq!(
            int(
                "fn pick(b: Bool) -> Int { match b { true => 1, false => 2 } } \
                 fn main() -> Int { pick(true) * 10 + pick(false) }"
            ),
            12
        );
    }

    #[test]
    fn match_enum_payloads() {
        assert_eq!(
            int("enum Option { Some(Int), None } \
                 fn unwrap_or(o: Option, fallback: Int) -> Int { \
                     match o { Option::Some(v) => v, Option::None => fallback } } \
                 fn main() -> Int { unwrap_or(Option::Some(5), 0) + unwrap_or(Option::None, 7) }"),
            12
        );
    }

    #[test]
    fn match_nested_patterns() {
        assert_eq!(
            int("enum Pair { P(Int, Bool) } \
                 fn f(p: Pair) -> Int { \
                     match p { Pair::P(0, true) => 1, Pair::P(n, false) => n, Pair::P(_, true) => 2 } } \
                 fn main() -> Int { f(Pair::P(0, true)) + f(Pair::P(5, false)) + f(Pair::P(9, true)) }"),
            8
        );
    }

    #[test]
    fn match_tuple_patterns() {
        assert_eq!(
            int("fn f(pair: (Bool, Int)) -> Int { \
                     match pair { (true, n) => n, (false, _) => 0 } } \
                 fn main() -> Int { f((true, 9)) + f((false, 9)) }"),
            9
        );
    }

    #[test]
    fn match_as_statement() {
        assert_eq!(int("fn main() -> Int { match 1 { _ => 2, }; 5 }"), 5);
    }

    // -- dereferencing ---------------------------------------------------------

    #[test]
    fn dereference_reads() {
        assert_eq!(
            int("fn main() -> Int { let value = 10; let r = &value; *r }"),
            10
        );
        assert_eq!(
            int("fn main() -> Int { let mut value = 10; let r = &mut value; *r }"),
            10
        );
        assert_eq!(
            int("fn main() -> Int { let value = 1; let r = &value; let rr = &r; **rr }"),
            1
        );
    }

    #[test]
    fn dereference_writes() {
        assert_eq!(
            int("fn main() -> Int { let mut value = 10; let r = &mut value; *r = 20; value }"),
            20
        );
        assert_eq!(
            int(
                "fn main() -> Int { let mut value = 1; let r = &mut value; *r = 5; *r = 7; value }"
            ),
            7
        );
    }

    #[test]
    fn dereference_aggregate_fields() {
        assert_eq!(
            int("struct P { x: Int } fn main() -> Int { let p = P { x: 7 }; let r = &p; (*r).x }"),
            7
        );
        assert_eq!(
            int("struct Inner { v: Int } struct Outer { inner: Inner } \
                 fn main() -> Int { \
                     let o = Outer { inner: Inner { v: 3 } }; \
                     let r = &o.inner.v; \
                     *r }"),
            3
        );
    }

    #[test]
    fn reborrow_writes_through_child() {
        assert_eq!(
            int("fn main() -> Int { \
                     let mut x = 1; \
                     let a = &mut x; \
                     let b = &mut *a; \
                     *b = 5; \
                     *a }"),
            5
        );
    }

    // -- reference storage model (internal primitive) -------------------------

    fn storage_interpreter(program: &MirProgram) -> Interpreter<'_> {
        Interpreter {
            program,
            config: InterpreterConfig::default(),
            steps: 0,
            stack: Vec::new(),
            trace: Vec::new(),
            next_frame_id: 0,
        }
    }

    fn push_storage_frame(interpreter: &mut Interpreter<'_>, locals: Vec<Option<Value>>) {
        let id = interpreter.next_frame_id;
        interpreter.next_frame_id += 1;
        interpreter.stack.push(Frame {
            id,
            fn_id: FnId(0),
            locals,
            block: BlockId(0),
            statement: 0,
            return_dest: None,
        });
    }

    #[test]
    fn reference_targets_identify_storage() {
        let program = empty_program();
        let mut interpreter = storage_interpreter(&program);
        push_storage_frame(&mut interpreter, vec![Some(Value::Int(1))]);
        let reference = Value::Ref {
            mutable: true,
            target: RefTarget {
                frame: 0,
                local: LocalId(0),
                projection: Vec::new(),
            },
        };
        assert_eq!(interpreter.read_through(&reference).unwrap(), Value::Int(1));
        interpreter
            .write_through(&reference, Value::Int(42))
            .unwrap();
        assert_eq!(
            interpreter.read_through(&reference).unwrap(),
            Value::Int(42)
        );
    }

    #[test]
    fn reference_targets_project_into_aggregates() {
        let program = empty_program();
        let mut interpreter = storage_interpreter(&program);
        push_storage_frame(
            &mut interpreter,
            vec![Some(Value::Struct(vec![Value::Int(1), Value::Bool(true)]))],
        );
        let reference = Value::Ref {
            mutable: false,
            target: RefTarget {
                frame: 0,
                local: LocalId(0),
                projection: vec![Projection::Field(1)],
            },
        };
        assert_eq!(
            interpreter.read_through(&reference).unwrap(),
            Value::Bool(true)
        );
    }

    #[test]
    fn stale_reference_targets_are_controlled_errors() {
        let program = empty_program();
        let interpreter = storage_interpreter(&program);
        let reference = Value::Ref {
            mutable: true,
            target: RefTarget {
                frame: 99,
                local: LocalId(0),
                projection: Vec::new(),
            },
        };
        let error = interpreter.read_through(&reference).unwrap_err();
        assert!(matches!(
            error.kind,
            RuntimeErrorKind::InvalidInstruction(_)
        ));
    }

    #[test]
    fn shared_references_cannot_be_written_through() {
        let program = empty_program();
        let mut interpreter = storage_interpreter(&program);
        push_storage_frame(&mut interpreter, vec![Some(Value::Int(1))]);
        let reference = Value::Ref {
            mutable: false,
            target: RefTarget {
                frame: 0,
                local: LocalId(0),
                projection: Vec::new(),
            },
        };
        assert!(
            interpreter
                .write_through(&reference, Value::Int(2))
                .is_err()
        );
    }

    fn empty_program() -> MirProgram {
        MirProgram {
            functions: Vec::new(),
            adts: Vec::new(),
            entry: None,
        }
    }

    #[test]
    fn mutable_bindings() {
        assert_eq!(
            int("fn main() -> Int { let mut x = 1; x = x + 2; x = x * 3; x }"),
            9
        );
        assert_eq!(
            run("fn main() -> Bool { let mut b = true; b = !b; b }").unwrap(),
            Value::Bool(false)
        );
    }

    #[test]
    fn struct_field_mutation() {
        assert_eq!(
            int("struct P { x: Int, y: Int } \
                 fn main() -> Int { let mut p = P { x: 1, y: 2 }; p.x = 10; p.y = 20; p.x + p.y }"),
            30
        );
    }

    #[test]
    fn nested_field_mutation() {
        assert_eq!(
            int("struct Inner { v: Int } struct Outer { inner: Inner } \
                 fn main() -> Int { \
                     let mut o = Outer { inner: Inner { v: 1 } }; \
                     o.inner.v = 42; \
                     o.inner.v }"),
            42
        );
    }

    #[test]
    fn mutation_in_loops() {
        assert_eq!(
            int("fn main() -> Int { \
                     let mut sum = 0; \
                     let mut i = 1; \
                     while i <= 5 { sum = sum + i; i = i + 1; }; \
                     sum }"),
            15
        );
    }

    #[test]
    fn mutation_in_branches() {
        assert_eq!(
            int("fn main() -> Int { let mut x = 1; if true { x = 2; } else { x = 3; }; x }"),
            2
        );
    }

    #[test]
    fn assignment_rhs_runtime_error() {
        let error = run("fn main() -> Int { let mut x = 0; x = 1 / 0; x }").unwrap_err();
        assert_eq!(error.kind, RuntimeErrorKind::DivisionByZero);
    }
}
