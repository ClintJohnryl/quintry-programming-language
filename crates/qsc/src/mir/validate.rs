//! MIR validation.
//!
//! The validator does not trust lowering: it re-checks identifiers, control
//! flow, operand types, and terminators before execution is allowed.
//!
//! [`validate`] returns a [`ValidatedProgram`], a wrapper with no public
//! constructor, so the interpreter can only be handed programs that passed
//! this pass.
//!
//! Note: a "missing terminator" is unrepresentable by construction - every
//! [`BasicBlock`](super::BasicBlock) owns exactly one [`Terminator`], and the
//! reachability check rejects reachable blocks that end in `Unreachable`.

use crate::diag::Span;

use super::{
    AdtKind, AggregateKind, BasicBlock, BinOp, BlockId, ConstValue, FnId, MirFn, MirProgram,
    MirType, Operand, Place, Projection, Rvalue, Statement, StatementKind, Terminator,
    TerminatorKind, UnOp,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidationError {
    pub message: String,
    pub function: Option<FnId>,
    pub block: Option<BlockId>,
    pub span: Option<Span>,
}

impl std::fmt::Display for ValidationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.function {
            Some(function) => write!(f, "fn {}: {}", function.0, self.message),
            None => f.write_str(&self.message),
        }
    }
}

/// Proof that a [`MirProgram`] passed validation.
#[derive(Clone, Copy, Debug)]
pub struct ValidatedProgram<'a> {
    program: &'a MirProgram,
}

impl<'a> ValidatedProgram<'a> {
    pub fn program(self) -> &'a MirProgram {
        self.program
    }
}

pub fn validate(program: &MirProgram) -> Result<ValidatedProgram<'_>, Vec<ValidationError>> {
    let mut validator = Validator {
        program,
        errors: Vec::new(),
        function: None,
        block: None,
    };
    validator.run();
    if validator.errors.is_empty() {
        Ok(ValidatedProgram { program })
    } else {
        Err(validator.errors)
    }
}

struct Validator<'a> {
    program: &'a MirProgram,
    errors: Vec<ValidationError>,
    function: Option<FnId>,
    block: Option<BlockId>,
}

impl Validator<'_> {
    fn error(&mut self, span: Option<Span>, message: impl Into<String>) {
        self.errors.push(ValidationError {
            message: message.into(),
            function: self.function,
            block: self.block,
            span,
        });
    }

    fn run(&mut self) {
        if let Some(entry) = self.program.entry
            && entry.0 as usize >= self.program.functions.len()
        {
            self.error(None, format!("entry function {} does not exist", entry.0));
        }
        for index in 0..self.program.functions.len() {
            self.function = Some(FnId(index as u32));
            self.block = None;
            let function = self.program.functions[index].clone();
            self.check_fn(FnId(index as u32), &function);
        }
    }

    fn check_fn(&mut self, id: FnId, function: &MirFn) {
        if function.blocks.is_empty() {
            self.error(Some(function.span), "function has no basic blocks");
            return;
        }
        for local in &function.locals {
            self.check_type(&local.ty, local.span);
        }
        self.check_type(&function.ret_ty, function.span);
        for (index, param) in function.params.iter().enumerate() {
            if param.0 as usize >= function.locals.len() {
                self.error(
                    Some(function.span),
                    format!("parameter {index} refers to unknown local _{}", param.0),
                );
            }
            if function.params[..index].contains(param) {
                self.error(
                    Some(function.span),
                    format!("parameter local _{} is listed twice", param.0),
                );
            }
        }

        for block_index in 0..function.blocks.len() {
            self.block = Some(BlockId(block_index as u32));
            let block = &function.blocks[block_index];
            for statement in &block.statements {
                self.check_statement(function, statement);
            }
            self.check_terminator(id, function, &block.terminator);
        }
        self.block = None;

        self.check_reachability(function);
    }

    fn check_type(&mut self, ty: &MirType, span: Span) {
        match ty {
            MirType::Adt(adt) => {
                if adt.0 as usize >= self.program.adts.len() {
                    self.error(Some(span), format!("unknown ADT id {}", adt.0));
                }
            }
            MirType::Tuple(elems) => {
                for elem in elems {
                    self.check_type(elem, span);
                }
            }
            MirType::Fn { params, ret } => {
                for param in params {
                    self.check_type(param, span);
                }
                self.check_type(ret, span);
            }
            MirType::Ref { inner, .. } => self.check_type(inner, span),
            MirType::Int
            | MirType::Bool
            | MirType::Text
            | MirType::Unit
            | MirType::Never
            | MirType::Error => {}
        }
    }

    fn fn_signature(&self, id: FnId) -> MirType {
        let function = &self.program.functions[id.0 as usize];
        let params = function
            .params
            .iter()
            .map(|param| function.locals[param.0 as usize].ty.clone())
            .collect();
        MirType::fn_type(params, function.ret_ty.clone())
    }

    fn place_type(&mut self, function: &MirFn, place: &Place) -> Option<MirType> {
        let Some(local) = function.locals.get(place.local.0 as usize) else {
            self.error(None, format!("unknown local _{}", place.local.0));
            return None;
        };
        let mut ty = local.ty.clone();
        // Set by a `Downcast` on an enum; consumed by the following `Field`.
        let mut downcast: Option<u32> = None;
        for projection in &place.projection {
            match projection {
                Projection::Downcast(variant) => match &ty {
                    MirType::Adt(adt) => {
                        if adt.0 as usize >= self.program.adts.len() {
                            self.error(None, format!("unknown ADT id {}", adt.0));
                            return None;
                        }
                        let info = &self.program.adts[adt.0 as usize];
                        if info.kind != AdtKind::Enum {
                            let name = info.name.clone();
                            self.error(None, format!("downcast on non-enum `{name}`"));
                            return None;
                        }
                        if *variant as usize >= info.variants.len() {
                            self.error(None, format!("unknown variant index {variant}"));
                            return None;
                        }
                        downcast = Some(*variant);
                    }
                    MirType::Error => return None,
                    other => {
                        let rendered = self.program.type_text(other);
                        self.error(None, format!("downcast on non-enum `{rendered}`"));
                        return None;
                    }
                },
                Projection::Deref => {
                    downcast = None;
                    match &ty {
                        MirType::Ref { inner, .. } => ty = (**inner).clone(),
                        MirType::Error => return None,
                        other => {
                            let rendered = self.program.type_text(other);
                            self.error(None, format!("cannot dereference `{rendered}`"));
                            return None;
                        }
                    }
                }
                Projection::Field(index) => {
                    let next = match &ty {
                        MirType::Tuple(elems) => {
                            downcast = None;
                            elems.get(*index as usize).cloned()
                        }
                        MirType::Adt(adt) => {
                            if adt.0 as usize >= self.program.adts.len() {
                                self.error(None, format!("unknown ADT id {}", adt.0));
                                return None;
                            }
                            let info = &self.program.adts[adt.0 as usize];
                            match info.kind {
                                AdtKind::Struct => {
                                    downcast = None;
                                    info.fields.get(*index as usize).cloned()
                                }
                                AdtKind::Enum => match downcast {
                                    Some(variant) => info.variants[variant as usize]
                                        .fields
                                        .get(*index as usize)
                                        .cloned(),
                                    None => {
                                        let name = info.name.clone();
                                        self.error(
                                            None,
                                            format!(
                                                "cannot project a field from enum `{name}` without a downcast"
                                            ),
                                        );
                                        return None;
                                    }
                                },
                            }
                        }
                        MirType::Error => return None,
                        other => {
                            let rendered = self.program.type_text(other);
                            self.error(None, format!("type `{rendered}` has no fields"));
                            return None;
                        }
                    };
                    match next {
                        Some(next) => ty = next,
                        None => {
                            self.error(None, format!("field index {index} is out of bounds"));
                            return None;
                        }
                    }
                }
            }
        }
        Some(ty)
    }

    fn operand_type(&mut self, function: &MirFn, operand: &Operand) -> Option<MirType> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_type(function, place),
            Operand::Const(value) => Some(match value {
                ConstValue::Int(_) => MirType::Int,
                ConstValue::Bool(_) => MirType::Bool,
                ConstValue::Text(_) => MirType::Text,
                ConstValue::Unit => MirType::Unit,
                ConstValue::Fn(id) => {
                    if id.0 as usize >= self.program.functions.len() {
                        self.error(None, format!("unknown function id {}", id.0));
                        return None;
                    }
                    self.fn_signature(*id)
                }
            }),
        }
    }

    fn expect_type(
        &mut self,
        span: Span,
        expected: Option<MirType>,
        actual: Option<MirType>,
        context: &str,
    ) {
        if let (Some(expected), Some(actual)) = (expected, actual) {
            if expected.is_error() || actual.is_error() {
                return;
            }
            if expected != actual {
                let expected_text = self.program.type_text(&expected);
                let actual_text = self.program.type_text(&actual);
                self.error(
                    Some(span),
                    format!(
                        "type mismatch in {context}: expected `{expected_text}`, found `{actual_text}`"
                    ),
                );
            }
        }
    }

    fn check_statement(&mut self, function: &MirFn, statement: &Statement) {
        let span = statement.span;
        if let StatementKind::Print { value, .. } = &statement.kind {
            match self.operand_type(function, value) {
                Some(MirType::Int | MirType::Bool | MirType::Text | MirType::Error) | None => {}
                Some(other) => {
                    let text = self.program.type_text(&other);
                    self.error(
                        Some(span),
                        format!("`print` expects `Int` or `Bool`, found `{text}`"),
                    );
                }
            }
            return;
        }
        let StatementKind::Assign(place, rvalue) = &statement.kind else {
            unreachable!("print statements return above")
        };
        let dest_ty = self.place_type(function, place);
        match rvalue {
            Rvalue::Use(operand) => {
                let ty = self.operand_type(function, operand);
                self.expect_type(span, dest_ty, ty, "assignment");
            }
            Rvalue::Binary(op, lhs, rhs) => {
                let left = self.operand_type(function, lhs);
                let right = self.operand_type(function, rhs);
                let result = match op {
                    // `Text + Text` concatenates.
                    BinOp::Add
                        if matches!(left, Some(MirType::Text))
                            || matches!(right, Some(MirType::Text)) =>
                    {
                        self.expect_type(span, Some(MirType::Text), left, "left operand");
                        self.expect_type(span, Some(MirType::Text), right, "right operand");
                        MirType::Text
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                        self.expect_type(span, Some(MirType::Int), left, "left operand");
                        self.expect_type(span, Some(MirType::Int), right, "right operand");
                        MirType::Int
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        self.expect_type(span, Some(MirType::Int), left, "left operand");
                        self.expect_type(span, Some(MirType::Int), right, "right operand");
                        MirType::Bool
                    }
                    BinOp::Eq | BinOp::Ne => {
                        if let (Some(left), Some(right)) = (&left, &right)
                            && left != right
                            && !left.is_error()
                            && !right.is_error()
                        {
                            let left_text = self.program.type_text(left);
                            let right_text = self.program.type_text(right);
                            self.error(
                                Some(span),
                                format!("cannot compare `{left_text}` with `{right_text}`"),
                            );
                        }
                        MirType::Bool
                    }
                    BinOp::And | BinOp::Or => {
                        self.expect_type(span, Some(MirType::Bool), left, "left operand");
                        self.expect_type(span, Some(MirType::Bool), right, "right operand");
                        MirType::Bool
                    }
                };
                self.expect_type(span, dest_ty, Some(result), "binary operation");
            }
            Rvalue::Unary(op, operand) => {
                let ty = self.operand_type(function, operand);
                let expected = match op {
                    UnOp::Neg => MirType::Int,
                    UnOp::Not => MirType::Bool,
                };
                self.expect_type(span, Some(expected.clone()), ty, "unary operand");
                self.expect_type(span, dest_ty, Some(expected), "unary operation");
            }
            Rvalue::Aggregate(kind, operands) => {
                let operand_types: Vec<Option<MirType>> = operands
                    .iter()
                    .map(|operand| self.operand_type(function, operand))
                    .collect();
                match kind {
                    AggregateKind::Tuple => {
                        let dest = dest_ty.clone();
                        match dest {
                            Some(MirType::Tuple(elems)) => {
                                if elems.len() != operands.len() {
                                    self.error(
                                        Some(span),
                                        format!(
                                            "tuple aggregate has {} operand(s) but its type has {} element(s)",
                                            operands.len(),
                                            elems.len()
                                        ),
                                    );
                                }
                                for (index, (expected, actual)) in elems
                                    .iter()
                                    .cloned()
                                    .zip(operand_types.iter().cloned())
                                    .enumerate()
                                {
                                    self.expect_type(
                                        span,
                                        Some(expected),
                                        actual,
                                        &format!("tuple element {index}"),
                                    );
                                }
                            }
                            Some(MirType::Unit) if operands.is_empty() => {}
                            Some(other) => {
                                let text = self.program.type_text(&other);
                                self.error(
                                    Some(span),
                                    format!("tuple aggregate assigned to `{text}`"),
                                );
                            }
                            None => {}
                        }
                    }
                    AggregateKind::Struct { adt } => {
                        if adt.0 as usize >= self.program.adts.len() {
                            self.error(Some(span), format!("unknown ADT id {}", adt.0));
                            return;
                        }
                        let info = &self.program.adts[adt.0 as usize];
                        if info.kind != AdtKind::Struct {
                            self.error(Some(span), "struct aggregate refers to an enum");
                        }
                        let fields = info.fields.clone();
                        if fields.len() != operands.len() {
                            self.error(
                                Some(span),
                                format!(
                                    "struct aggregate has {} operand(s) but the struct has {} field(s)",
                                    operands.len(),
                                    fields.len()
                                ),
                            );
                        }
                        for (index, (expected, actual)) in fields
                            .into_iter()
                            .zip(operand_types.iter().cloned())
                            .enumerate()
                        {
                            self.expect_type(
                                span,
                                Some(expected),
                                actual,
                                &format!("struct field {index}"),
                            );
                        }
                        self.expect_type(
                            span,
                            dest_ty,
                            Some(MirType::Adt(*adt)),
                            "struct aggregate",
                        );
                    }
                    AggregateKind::Enum { adt, variant } => {
                        if adt.0 as usize >= self.program.adts.len() {
                            self.error(Some(span), format!("unknown ADT id {}", adt.0));
                            return;
                        }
                        let info = &self.program.adts[adt.0 as usize];
                        if info.kind != AdtKind::Enum {
                            self.error(Some(span), "enum aggregate refers to a struct");
                            return;
                        }
                        let Some(variant_info) = info.variants.get(*variant as usize) else {
                            self.error(Some(span), format!("unknown variant index {variant}"));
                            return;
                        };
                        let fields = variant_info.fields.clone();
                        if fields.len() != operands.len() {
                            self.error(
                                Some(span),
                                format!(
                                    "enum aggregate has {} operand(s) but the variant has {} field(s)",
                                    operands.len(),
                                    fields.len()
                                ),
                            );
                        }
                        for (index, (expected, actual)) in fields
                            .into_iter()
                            .zip(operand_types.iter().cloned())
                            .enumerate()
                        {
                            self.expect_type(
                                span,
                                Some(expected),
                                actual,
                                &format!("variant field {index}"),
                            );
                        }
                        self.expect_type(span, dest_ty, Some(MirType::Adt(*adt)), "enum aggregate");
                    }
                }
            }
            Rvalue::Ref { mutable, place } => {
                let inner = self.place_type(function, place);
                if let Some(inner) = inner {
                    let expected = MirType::Ref {
                        mutable: *mutable,
                        inner: Box::new(inner),
                    };
                    self.expect_type(span, dest_ty, Some(expected), "reference creation");
                }
            }
            Rvalue::Input => {
                self.expect_type(span, Some(MirType::Text), dest_ty, "input");
            }
            Rvalue::ToText(operand) => {
                match self.operand_type(function, operand) {
                    Some(MirType::Int | MirType::Bool | MirType::Text | MirType::Error) | None => {}
                    Some(other) => {
                        let text = self.program.type_text(&other);
                        self.error(
                            Some(span),
                            format!("`to_string` expects `Int`, `Bool` or `Text`, found `{text}`"),
                        );
                    }
                }
                self.expect_type(span, Some(MirType::Text), dest_ty, "to_string");
            }
            Rvalue::Discriminant(place) => {
                let place_ty = self.place_type(function, place);
                match &place_ty {
                    Some(MirType::Adt(adt)) => {
                        let is_enum = self
                            .program
                            .adts
                            .get(adt.0 as usize)
                            .is_some_and(|info| info.kind == AdtKind::Enum);
                        if !is_enum {
                            self.error(Some(span), "`discriminant` requires an enum place");
                        }
                    }
                    Some(MirType::Error) | None => {}
                    Some(other) => {
                        let text = self.program.type_text(other);
                        self.error(
                            Some(span),
                            format!("`discriminant` requires an enum place, found `{text}`"),
                        );
                    }
                }
                self.expect_type(span, dest_ty, Some(MirType::Int), "discriminant");
            }
            Rvalue::Call { callee, args } => {
                let callee_ty = self.operand_type(function, callee);
                match callee_ty {
                    Some(MirType::Fn { params, ret }) => {
                        if args.len() != params.len() {
                            self.error(
                                Some(span),
                                format!(
                                    "call has {} argument(s) but the callee takes {}",
                                    args.len(),
                                    params.len()
                                ),
                            );
                        }
                        for (index, (arg, param)) in args.iter().zip(params.iter()).enumerate() {
                            let arg_ty = self.operand_type(function, arg);
                            self.expect_type(
                                span,
                                Some(param.clone()),
                                arg_ty,
                                &format!("argument {}", index + 1),
                            );
                        }
                        self.expect_type(span, dest_ty, Some(*ret), "call result");
                    }
                    Some(other) => {
                        let text = self.program.type_text(&other);
                        self.error(
                            Some(span),
                            format!("callee is not a function (type `{text}`)"),
                        );
                    }
                    None => {}
                }
            }
        }
    }

    fn check_terminator(&mut self, _id: FnId, function: &MirFn, terminator: &Terminator) {
        let span = terminator.span;
        let block_count = function.blocks.len();
        match &terminator.kind {
            TerminatorKind::Return(operand) => match operand {
                Some(operand) => {
                    let ty = self.operand_type(function, operand);
                    self.expect_type(span, Some(function.ret_ty.clone()), ty, "return value");
                }
                None => {
                    if !matches!(
                        function.ret_ty,
                        MirType::Unit | MirType::Never | MirType::Error
                    ) {
                        let text = self.program.type_text(&function.ret_ty);
                        self.error(
                            Some(span),
                            format!("return without a value in a function returning `{text}`"),
                        );
                    }
                }
            },
            TerminatorKind::Goto(target) => {
                if target.0 as usize >= block_count {
                    self.error(
                        Some(span),
                        format!("goto targets unknown block {}", target.0),
                    );
                }
            }
            TerminatorKind::Branch {
                cond,
                then_block,
                else_block,
            } => {
                if then_block.0 as usize >= block_count {
                    self.error(
                        Some(span),
                        format!("branch targets unknown block {}", then_block.0),
                    );
                }
                if else_block.0 as usize >= block_count {
                    self.error(
                        Some(span),
                        format!("branch targets unknown block {}", else_block.0),
                    );
                }
                let cond_ty = self.operand_type(function, cond);
                self.expect_type(span, Some(MirType::Bool), cond_ty, "branch condition");
            }
            TerminatorKind::Unreachable => {}
            TerminatorKind::Trap => {}
        }
    }

    /// Every block reachable from the entry block must not end in
    /// `Unreachable`; that would mean lowering left a hole in the CFG.
    fn check_reachability(&mut self, function: &MirFn) {
        let mut reachable = vec![false; function.blocks.len()];
        reachable[0] = true;
        let mut queue = vec![BlockId(0)];
        while let Some(block) = queue.pop() {
            let BasicBlock { terminator, .. } = &function.blocks[block.0 as usize];
            let mut visit = |target: BlockId| {
                // Invalid targets were already reported by the terminator
                // check; never index out of bounds here.
                if (target.0 as usize) < reachable.len() && !reachable[target.0 as usize] {
                    reachable[target.0 as usize] = true;
                    queue.push(target);
                }
            };
            match &terminator.kind {
                TerminatorKind::Goto(target) => visit(*target),
                TerminatorKind::Branch {
                    then_block,
                    else_block,
                    ..
                } => {
                    visit(*then_block);
                    visit(*else_block);
                }
                TerminatorKind::Return(_) => {}
                TerminatorKind::Unreachable => {
                    self.block = Some(block);
                    self.error(
                        Some(terminator.span),
                        "reachable block ends in `unreachable`",
                    );
                }
                TerminatorKind::Trap => {}
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{MirProgram, Rvalue, StatementKind};
    use crate::test_support::compile_to_mir;

    fn first_branch(program: &mut MirProgram) -> &mut Terminator {
        program
            .functions
            .iter_mut()
            .flat_map(|function| function.blocks.iter_mut())
            .map(|block| &mut block.terminator)
            .find(|terminator| matches!(terminator.kind, TerminatorKind::Branch { .. }))
            .expect("a branch terminator")
    }

    #[test]
    fn valid_program_passes() {
        let program = compile_to_mir("fn main() -> Int { 1 + 2 }");
        assert!(validate(&program).is_ok());
    }

    #[test]
    fn text_program_passes() {
        let program = compile_to_mir("fn main() -> Text { let a = \"x\"; print(a); a + \"y\" }");
        assert!(validate(&program).is_ok());
    }

    #[test]
    fn invalid_block_target_is_rejected() {
        let mut program = compile_to_mir("fn main(c: Bool) -> Int { if c { 1 } else { 2 } }");
        let terminator = first_branch(&mut program);
        let TerminatorKind::Branch { then_block, .. } = &mut terminator.kind else {
            unreachable!()
        };
        *then_block = BlockId(999);
        let errors = validate(&program).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("unknown block 999"))
        );
    }

    #[test]
    fn invalid_local_reference_is_rejected() {
        let mut program = compile_to_mir("fn main() -> Int { 1 }");
        let statement = &mut program.functions[0].blocks[0].statements[0];
        let StatementKind::Assign(place, _) = &mut statement.kind else {
            panic!("expected an assignment");
        };
        place.local = crate::mir::LocalId(999);
        let errors = validate(&program).unwrap_err();
        assert!(errors.iter().any(|e| e.message.contains("unknown local")));
    }

    #[test]
    fn invalid_function_reference_is_rejected() {
        let mut program = compile_to_mir("fn helper() -> Int { 1 } fn main() -> Int { helper() }");
        let mut found = false;
        for function in &mut program.functions {
            for block in &mut function.blocks {
                for statement in &mut block.statements {
                    match &mut statement.kind {
                        // Direct callee (preferred lowering shape).
                        StatementKind::Assign(
                            _,
                            Rvalue::Call {
                                callee: Operand::Const(ConstValue::Fn(id)),
                                ..
                            },
                        ) => {
                            *id = FnId(999);
                            found = true;
                        }
                        // Callee passed through a temporary.
                        StatementKind::Assign(
                            _,
                            Rvalue::Use(Operand::Const(ConstValue::Fn(id))),
                        ) => {
                            *id = FnId(999);
                            found = true;
                        }
                        _ => {}
                    }
                }
            }
        }
        assert!(found, "expected a function reference in the lowered MIR");
        let errors = validate(&program).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("unknown function id 999"))
        );
    }

    #[test]
    fn wrong_return_type_is_rejected() {
        let mut program = compile_to_mir("fn main() -> Int { 1 }");
        program.functions[0].ret_ty = MirType::Bool;
        let errors = validate(&program).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("type mismatch in return value"))
        );
    }

    #[test]
    fn reachable_unreachable_block_is_rejected() {
        let mut program = compile_to_mir("fn main() -> Int { 1 }");
        program.functions[0].blocks[0].terminator = Terminator {
            kind: TerminatorKind::Unreachable,
            span: Span::default(),
        };
        let errors = validate(&program).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("reachable block ends in `unreachable`"))
        );
    }

    #[test]
    fn non_function_callee_is_rejected() {
        let mut program = compile_to_mir("fn helper() -> Int { 1 } fn main() -> Int { helper() }");
        let mut found = false;
        for function in &mut program.functions {
            for block in &mut function.blocks {
                for statement in &mut block.statements {
                    if let StatementKind::Assign(_, Rvalue::Call { callee, .. }) =
                        &mut statement.kind
                    {
                        *callee = Operand::Const(ConstValue::Int(1));
                        found = true;
                    }
                }
            }
        }
        assert!(found, "expected a call in the lowered MIR");
        let errors = validate(&program).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("callee is not a function"))
        );
    }

    #[test]
    fn validated_program_cannot_be_forged() {
        // `ValidatedProgram` has a private field; the only way to obtain one
        // is through `validate`. This test documents that guarantee.
        let program = compile_to_mir("fn main() -> Int { 1 }");
        let validated = validate(&program).unwrap();
        assert_eq!(validated.program().functions.len(), 1);
    }
}
