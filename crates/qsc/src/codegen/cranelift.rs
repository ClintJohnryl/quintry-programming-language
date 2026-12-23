//! Cranelift JIT backend.
//!
//! Consumes only validated MIR. The MIR interpreter remains the semantic
//! reference; this backend must agree with it, and differential tests enforce
//! that.
//!
//! # Supported subset (M5)
//!
//! - `Int` (i64), `Bool` (i8, 0/1), `Unit` (no machine value)
//! - function references and references as opaque pointer-sized values
//! - arithmetic, comparisons, boolean logic, unary `-`/`!`
//! - locals, calls, returns, conditional and unconditional branches
//!
//! `Text`, tuples, structs and enums have no established native runtime
//! representation yet and are rejected with a structured error, never
//! miscompiled.
//!
//! # Internal calling convention (not a stable external guarantee)
//!
//! SystemV on x86-64 Linux: scalars are passed directly, `Unit` occupies no
//! machine slot, and functions return one scalar (or nothing). This ABI is
//! internal to the compiler and may change freely.
//!
//! # Runtime errors
//!
//! Trapping operations call `quintry_rt_error(code, fn, start, end)` and jump
//! to a per-function error exit that returns zero values. After every call,
//! generated code calls `quintry_rt_pending_error()` and propagates non-zero
//! results upward. The driver inspects the recorded error after `main`
//! returns, which keeps error behavior identical to the interpreter's.

use cranelift_codegen::Context;
use cranelift_codegen::ir::{
    self, AbiParam, Block, InstBuilder, Signature, TrapCode, Type, Value, condcodes::IntCC, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId, Linkage, Module, default_libcall_names};

use crate::diag::Span;
use crate::mir::interp::{RuntimeError, RuntimeErrorKind, Value as RuntimeValue};
use crate::mir::validate::ValidatedProgram;
use crate::mir::{
    BinOp, BlockId, ConstValue, FnId, MirFn, MirProgram, MirType, Operand, Place, Rvalue,
    Statement, StatementKind, Terminator, TerminatorKind, UnOp,
};

use super::CodegenError;
use super::runtime::{self, quintry_rt_error, quintry_rt_pending_error};

// ---------------------------------------------------------------------------
// Public entry point
// ---------------------------------------------------------------------------

pub struct CompileOutput {
    /// Deterministic CLIF text of every translated function.
    pub clif: String,
    pub result: Result<CompiledProgram, Vec<CodegenError>>,
}

pub fn compile(program: ValidatedProgram<'_>) -> CompileOutput {
    match Backend::new() {
        Ok(backend) => backend.compile_program(program),
        Err(error) => CompileOutput {
            clif: String::new(),
            result: Err(vec![error]),
        },
    }
}

/// A compiled program with finalized JIT code. Keeps the code memory alive.
pub struct CompiledProgram {
    _module: JITModule,
    entry: *const u8,
    entry_signature: EntrySignature,
    function_addresses: Vec<*const u8>,
    function_files: Vec<String>,
}

impl CompiledProgram {
    /// Runs the entry point. The same error categories and spans as the
    /// interpreter are reported, so differential tests can compare them.
    pub fn run(&self) -> Result<RuntimeValue, RuntimeError> {
        runtime::clear_error();
        let raw = trampoline::invoke(self.entry, self.entry_signature);
        let value = match raw {
            trampoline::RawValue::Unit => RuntimeValue::Unit,
            trampoline::RawValue::Int(value) => RuntimeValue::Int(value),
            trampoline::RawValue::Bool(value) => RuntimeValue::Bool(value),
            trampoline::RawValue::Ptr(pointer) => {
                let index = self
                    .function_addresses
                    .iter()
                    .position(|address| *address == pointer);
                match index {
                    Some(index) => RuntimeValue::Fn(FnId(index as u32)),
                    None => {
                        return Err(RuntimeError {
                            kind: RuntimeErrorKind::InvalidInstruction(
                                "native code returned an unknown function pointer".to_string(),
                            ),
                            file: None,
                            span: None,
                        });
                    }
                }
            }
        };
        match runtime::take_error() {
            Some(error) => Err(self.runtime_error(&error)),
            None => Ok(value),
        }
    }

    fn runtime_error(&self, error: &runtime::NativeError) -> RuntimeError {
        let kind = match error.code {
            runtime::ERROR_DIVISION_BY_ZERO => RuntimeErrorKind::DivisionByZero,
            runtime::ERROR_OVERFLOW => RuntimeErrorKind::Overflow,
            other => RuntimeErrorKind::InvalidInstruction(format!(
                "unknown native runtime error code {other}"
            )),
        };
        RuntimeError {
            kind,
            file: self.function_files.get(error.function as usize).cloned(),
            span: Some(Span::new(
                error.span_start as usize,
                error.span_end as usize,
            )),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum EntrySignature {
    Unit,
    Int,
    Bool,
    Ptr,
}

// ---------------------------------------------------------------------------
// The one unsafe boundary
// ---------------------------------------------------------------------------

/// Invoking JIT-generated code has no safe Rust API. This module is the only
/// place in the project allowed to use `unsafe`, and only for the function
/// pointer transmute; every other module is `#![deny(unsafe_code)]`-checked.
#[allow(unsafe_code)]
mod trampoline {
    use super::EntrySignature;

    pub enum RawValue {
        Unit,
        Int(i64),
        Bool(bool),
        Ptr(*const u8),
    }

    /// Invokes finalized JIT code.
    ///
    /// # Safety
    ///
    /// `address` must point to code generated with exactly the C signature
    /// selected by `signature`, and the JIT module that owns the code must be
    /// alive for the duration of the call. Both are guaranteed by
    /// `CompiledProgram`, the only caller.
    pub fn invoke(address: *const u8, signature: EntrySignature) -> RawValue {
        match signature {
            EntrySignature::Unit => {
                // SAFETY: see the function documentation.
                let function: extern "C" fn() = unsafe { std::mem::transmute(address) };
                function();
                RawValue::Unit
            }
            EntrySignature::Int => {
                // SAFETY: see the function documentation.
                let function: extern "C" fn() -> i64 = unsafe { std::mem::transmute(address) };
                RawValue::Int(function())
            }
            EntrySignature::Bool => {
                // SAFETY: see the function documentation.
                let function: extern "C" fn() -> i8 = unsafe { std::mem::transmute(address) };
                RawValue::Bool(function() != 0)
            }
            EntrySignature::Ptr => {
                // SAFETY: see the function documentation.
                let function: extern "C" fn() -> *const u8 =
                    unsafe { std::mem::transmute(address) };
                RawValue::Ptr(function())
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Backend
// ---------------------------------------------------------------------------

struct RuntimeFuncs {
    error: FuncId,
    pending: FuncId,
}

struct Backend {
    module: JITModule,
    pointer: Type,
    call_conv: CallConv,
    /// Indexed by [`FnId`].
    func_ids: Vec<Option<FuncId>>,
    signatures: Vec<Option<Signature>>,
    runtime: RuntimeFuncs,
    clif: String,
    errors: Vec<CodegenError>,
}

impl Backend {
    fn new() -> Result<Self, CodegenError> {
        let mut flags_builder = settings::builder();
        flags_builder
            .set("use_colocated_libcalls", "false")
            .map_err(|error| CodegenError::new(None, error.to_string()))?;
        flags_builder
            .set("is_pic", "false")
            .map_err(|error| CodegenError::new(None, error.to_string()))?;
        let flags = settings::Flags::new(flags_builder);
        let isa = cranelift_native::builder()
            .map_err(|error| CodegenError::new(None, format!("unsupported host: {error}")))?
            .finish(flags)
            .map_err(|error| CodegenError::new(None, format!("cannot build host ISA: {error}")))?;
        let pointer = isa.pointer_type();
        let call_conv = isa.default_call_conv();

        let mut jit_builder = JITBuilder::with_isa(isa, default_libcall_names());
        jit_builder.symbol(
            "quintry_rt_error",
            quintry_rt_error as *const () as *const u8,
        );
        jit_builder.symbol(
            "quintry_rt_pending_error",
            quintry_rt_pending_error as *const () as *const u8,
        );
        let mut module = JITModule::new(jit_builder);

        let error = declare_runtime(
            &mut module,
            call_conv,
            "quintry_rt_error",
            &[types::I64, types::I64, types::I64, types::I64],
            false,
        )?;
        let pending = declare_runtime(
            &mut module,
            call_conv,
            "quintry_rt_pending_error",
            &[],
            true,
        )?;

        Ok(Backend {
            module,
            pointer,
            call_conv,
            func_ids: Vec::new(),
            signatures: Vec::new(),
            runtime: RuntimeFuncs { error, pending },
            clif: String::new(),
            errors: Vec::new(),
        })
    }

    fn compile_program(mut self, program: ValidatedProgram<'_>) -> CompileOutput {
        let mir = program.program();
        self.compile_functions(mir);
        let clif = std::mem::take(&mut self.clif);
        if !self.errors.is_empty() {
            return CompileOutput {
                clif,
                result: Err(self.errors),
            };
        }

        if let Err(error) = self.module.finalize_definitions() {
            return CompileOutput {
                clif,
                result: Err(vec![CodegenError::new(
                    None,
                    format!("cannot finalize JIT module: {error}"),
                )]),
            };
        }

        let Some(entry_fn) = mir.entry else {
            return CompileOutput {
                clif,
                result: Err(vec![CodegenError::new(
                    None,
                    "the program has no entry point",
                )]),
            };
        };
        let entry_mir = &mir.functions[entry_fn.0 as usize];
        if !entry_mir.params.is_empty() {
            return CompileOutput {
                clif,
                result: Err(vec![
                    CodegenError::new(
                        Some(entry_mir.span),
                        "the entry point `main` must take no arguments",
                    )
                    .with_file(&entry_mir.file),
                ]),
            };
        }
        let entry_signature = match &entry_mir.ret_ty {
            MirType::Int => EntrySignature::Int,
            MirType::Bool => EntrySignature::Bool,
            MirType::Unit | MirType::Never => EntrySignature::Unit,
            MirType::Fn { .. } => EntrySignature::Ptr,
            _ => {
                return CompileOutput {
                    clif,
                    result: Err(vec![CodegenError::new(
                        Some(entry_mir.span),
                        "the return type of `main` is not supported by the Cranelift backend yet",
                    )
                    .with_file(&entry_mir.file)]),
                };
            }
        };

        let Some(Some(entry_func)) = self.func_ids.get(entry_fn.0 as usize).copied() else {
            return CompileOutput {
                clif,
                result: Err(vec![
                    CodegenError::new(
                        Some(entry_mir.span),
                        "the entry point could not be compiled",
                    )
                    .with_file(&entry_mir.file),
                ]),
            };
        };
        let entry = self.module.get_finalized_function(entry_func);
        let function_addresses = self
            .func_ids
            .iter()
            .map(|id| match id {
                Some(id) => self.module.get_finalized_function(*id),
                None => std::ptr::null(),
            })
            .collect();
        let function_files = mir
            .functions
            .iter()
            .map(|function| function.file.clone())
            .collect();

        CompileOutput {
            clif,
            result: Ok(CompiledProgram {
                _module: self.module,
                entry,
                entry_signature,
                function_addresses,
                function_files,
            }),
        }
    }

    fn compile_functions(&mut self, mir: &MirProgram) {
        // Declare every function first so calls can reference any of them.
        for (index, function) in mir.functions.iter().enumerate() {
            let params: Vec<MirType> = function
                .params
                .iter()
                .map(|param| function.locals[param.0 as usize].ty.clone())
                .collect();
            let name = format!("quintry_fn_{index}");
            match make_signature(self.call_conv, self.pointer, &params, &function.ret_ty) {
                Ok(signature) => {
                    match self
                        .module
                        .declare_function(&name, Linkage::Local, &signature)
                    {
                        Ok(id) => {
                            self.func_ids.push(Some(id));
                            self.signatures.push(Some(signature));
                        }
                        Err(error) => {
                            self.errors.push(
                                CodegenError::new(
                                    Some(function.span),
                                    format!("cannot declare `{name}`: {error}"),
                                )
                                .with_file(&function.file),
                            );
                            self.func_ids.push(None);
                            self.signatures.push(None);
                        }
                    }
                }
                Err(mut error) => {
                    if error.span.is_none() {
                        error.span = Some(function.span);
                    }
                    error.file = Some(function.file.clone());
                    self.errors.push(error);
                    self.func_ids.push(None);
                    self.signatures.push(None);
                }
            }
        }

        // Translate and define.
        for index in 0..mir.functions.len() {
            let (Some(func_id), Some(signature)) =
                (self.func_ids[index], self.signatures[index].clone())
            else {
                continue;
            };
            let mut ctx = Context::new();
            ctx.func.signature = signature;
            ctx.func.name = ir::UserFuncName::user(0, func_id.as_u32());
            let mut builder_ctx = FunctionBuilderContext::new();
            let errors = translate_function(
                &mut self.module,
                &mut ctx,
                &mut builder_ctx,
                mir,
                FnId(index as u32),
                &self.func_ids,
                &self.runtime,
                self.pointer,
                self.call_conv,
            );
            self.errors.extend(errors);
            let clif = format!("; fn {index}\n{ctx_func_text}\n", ctx_func_text = ctx.func);
            self.clif.push_str(&clif);
            if let Err(error) = self.module.define_function(func_id, &mut ctx) {
                self.errors.push(
                    CodegenError::new(
                        Some(mir.functions[index].span),
                        format!("cannot define function: {error}"),
                    )
                    .with_file(&mir.functions[index].file),
                );
            }
        }
    }
}

fn declare_runtime(
    module: &mut JITModule,
    call_conv: CallConv,
    name: &str,
    params: &[Type],
    returns_i64: bool,
) -> Result<FuncId, CodegenError> {
    let mut signature = Signature::new(call_conv);
    for param in params {
        signature.params.push(AbiParam::new(*param));
    }
    if returns_i64 {
        signature.returns.push(AbiParam::new(types::I64));
    }
    module
        .declare_function(name, Linkage::Import, &signature)
        .map_err(|error| {
            CodegenError::new(
                None,
                format!("cannot declare runtime function `{name}`: {error}"),
            )
        })
}

// ---------------------------------------------------------------------------
// Type mapping and signatures
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum MachineType {
    Value(Type),
    /// `Unit`/`Never`: no machine value.
    Nothing,
    Unsupported,
}

fn machine_type(pointer: Type, ty: &MirType) -> MachineType {
    match ty {
        MirType::Int => MachineType::Value(types::I64),
        MirType::Bool => MachineType::Value(types::I8),
        MirType::Unit | MirType::Never => MachineType::Nothing,
        // References are opaque pointers until borrow checking defines more.
        MirType::Fn { .. } | MirType::Ref { .. } => MachineType::Value(pointer),
        MirType::Text | MirType::Tuple(_) | MirType::Adt(_) | MirType::Error => {
            MachineType::Unsupported
        }
    }
}

fn make_signature(
    call_conv: CallConv,
    pointer: Type,
    params: &[MirType],
    ret: &MirType,
) -> Result<Signature, CodegenError> {
    let mut signature = Signature::new(call_conv);
    for param in params {
        match machine_type(pointer, param) {
            MachineType::Value(ty) => signature.params.push(AbiParam::new(ty)),
            MachineType::Nothing => {}
            MachineType::Unsupported => {
                return Err(CodegenError::new(
                    None,
                    "a parameter type is not supported by the Cranelift backend yet",
                ));
            }
        }
    }
    match machine_type(pointer, ret) {
        MachineType::Value(ty) => signature.returns.push(AbiParam::new(ty)),
        MachineType::Nothing => {}
        MachineType::Unsupported => {
            return Err(CodegenError::new(
                None,
                "the return type is not supported by the Cranelift backend yet",
            ));
        }
    }
    Ok(signature)
}

// ---------------------------------------------------------------------------
// Function translation
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn translate_function(
    module: &mut JITModule,
    ctx: &mut Context,
    builder_ctx: &mut FunctionBuilderContext,
    program: &MirProgram,
    fn_id: FnId,
    func_ids: &[Option<FuncId>],
    runtime: &RuntimeFuncs,
    pointer: Type,
    call_conv: CallConv,
) -> Vec<CodegenError> {
    let function = &program.functions[fn_id.0 as usize];
    let mut builder = FunctionBuilder::new(&mut ctx.func, builder_ctx);
    let error_return = builder.create_block();
    let translation = Translation {
        module,
        builder,
        program,
        function,
        fn_id,
        func_ids,
        runtime,
        pointer,
        call_conv,
        blocks: Vec::new(),
        vars: Vec::new(),
        error_return,
        errors: Vec::new(),
    };
    translation.run()
}

struct Translation<'a, 'b, 'c> {
    module: &'a mut JITModule,
    builder: FunctionBuilder<'b>,
    program: &'c MirProgram,
    function: &'c MirFn,
    fn_id: FnId,
    func_ids: &'c [Option<FuncId>],
    runtime: &'c RuntimeFuncs,
    pointer: Type,
    call_conv: CallConv,
    blocks: Vec<Block>,
    vars: Vec<Option<Variable>>,
    error_return: Block,
    errors: Vec<CodegenError>,
}

impl Translation<'_, '_, '_> {
    fn error(&mut self, span: Span, message: impl Into<String>) {
        self.errors
            .push(CodegenError::unsupported(span, message).with_file(&self.function.file));
    }

    fn internal_error(&mut self, message: impl Into<String>) {
        self.errors.push(CodegenError::new(None, message));
    }

    fn run(mut self) -> Vec<CodegenError> {
        for _ in 0..self.function.blocks.len() {
            self.blocks.push(self.builder.create_block());
        }

        // One SSA variable per supported local.
        for index in 0..self.function.locals.len() {
            let ty = self.function.locals[index].ty.clone();
            let span = self.function.locals[index].span;
            match machine_type(self.pointer, &ty) {
                MachineType::Value(machine) => {
                    let var = self.builder.declare_var(machine);
                    self.vars.push(Some(var));
                }
                MachineType::Nothing => self.vars.push(None),
                MachineType::Unsupported => {
                    self.error(
                        span,
                        "this type is not supported by the Cranelift backend yet",
                    );
                    self.vars.push(None);
                }
            }
        }

        let entry = self.blocks[0];
        self.builder.append_block_params_for_function_params(entry);

        for block_index in 0..self.function.blocks.len() {
            let block = self.blocks[block_index];
            self.builder.switch_to_block(block);

            if block_index == 0 {
                // Zero-initialize every local. MIR can read uninitialized
                // locals in unreachable blocks, and Cranelift's SSA
                // construction requires a dominating definition; unreachable
                // values are never observed.
                for index in 0..self.vars.len() {
                    let Some(var) = self.vars[index] else {
                        continue;
                    };
                    let MachineType::Value(machine) =
                        machine_type(self.pointer, &self.function.locals[index].ty)
                    else {
                        continue;
                    };
                    let zero = self.builder.ins().iconst(machine, 0);
                    self.builder.def_var(var, zero);
                }

                // Bind parameters from the entry block's machine parameters.
                let entry_params = self.builder.block_params(entry).to_vec();
                let mut machine_index = 0;
                for param in &self.function.params {
                    let ty = self.function.locals[param.0 as usize].ty.clone();
                    if let MachineType::Value(_) = machine_type(self.pointer, &ty) {
                        if let Some(var) = self.vars[param.0 as usize] {
                            self.builder.def_var(var, entry_params[machine_index]);
                        }
                        machine_index += 1;
                    }
                }
            }

            let mir_block = &self.function.blocks[block_index];
            for statement in &mir_block.statements {
                self.translate_statement(statement);
            }
            self.translate_terminator(&mir_block.terminator);
        }

        // Error exit: return zero values; the caller checks the error flag.
        self.builder.switch_to_block(self.error_return);
        let zeros = self.zero_return_values();
        self.builder.ins().return_(&zeros);

        self.builder.seal_all_blocks();
        let frontend_config = self.module.target_config();
        self.builder.finalize(frontend_config);
        self.errors
    }

    fn zero_return_values(&mut self) -> Vec<Value> {
        match machine_type(self.pointer, &self.function.ret_ty) {
            MachineType::Value(machine) => vec![self.builder.ins().iconst(machine, 0)],
            _ => Vec::new(),
        }
    }

    fn translate_statement(&mut self, statement: &Statement) {
        let StatementKind::Assign(place, rvalue) = &statement.kind;
        let span = statement.span;
        match rvalue {
            Rvalue::Use(operand) => {
                if let Some(value) = self.operand(operand, span) {
                    self.assign(place, value, span);
                }
            }
            Rvalue::Binary(op, lhs, rhs) => {
                let (Some(left), Some(right)) = (self.operand(lhs, span), self.operand(rhs, span))
                else {
                    return;
                };
                if let Some(value) = self.binary(*op, left, right, span) {
                    self.assign(place, value, span);
                }
            }
            Rvalue::Unary(op, operand) => {
                let Some(value) = self.operand(operand, span) else {
                    return;
                };
                if let Some(result) = self.unary(*op, value, span) {
                    self.assign(place, result, span);
                }
            }
            Rvalue::Aggregate(_, _) => {
                self.error(
                    span,
                    "aggregate values are not supported by the Cranelift backend yet",
                );
            }
            Rvalue::Discriminant(_) => {
                self.error(
                    span,
                    "`discriminant` is not supported by the Cranelift backend yet (aggregate values are not supported)",
                );
            }
            Rvalue::Call { callee, args } => self.translate_call(place, callee, args, span),
        }
    }

    fn translate_terminator(&mut self, terminator: &Terminator) {
        let span = terminator.span;
        match &terminator.kind {
            TerminatorKind::Return(operand) => {
                let values: Vec<Value> = match operand {
                    Some(operand) => self.operand(operand, span).into_iter().collect(),
                    None => Vec::new(),
                };
                self.builder.ins().return_(&values);
            }
            TerminatorKind::Goto(target) => {
                let block = self.block(*target);
                self.builder.ins().jump(block, &[]);
            }
            TerminatorKind::Branch {
                cond,
                then_block,
                else_block,
            } => {
                let Some(condition) = self.operand(cond, span) else {
                    self.builder.ins().trap(TrapCode::unwrap_user(1));
                    return;
                };
                let then_block = self.block(*then_block);
                let else_block = self.block(*else_block);
                self.builder
                    .ins()
                    .brif(condition, then_block, &[], else_block, &[]);
            }
            TerminatorKind::Unreachable => {
                self.builder.ins().trap(TrapCode::unwrap_user(1));
            }
            TerminatorKind::Trap => {
                self.builder.ins().trap(TrapCode::unwrap_user(2));
            }
        }
    }

    fn block(&mut self, id: BlockId) -> Block {
        match self.blocks.get(id.0 as usize) {
            Some(block) => *block,
            None => {
                self.internal_error(format!("block {} does not exist", id.0));
                self.blocks[0]
            }
        }
    }

    fn operand(&mut self, operand: &Operand, span: Span) -> Option<Value> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.read_place(place, span),
            Operand::Const(value) => self.constant(value, span),
        }
    }

    fn read_place(&mut self, place: &Place, span: Span) -> Option<Value> {
        if !place.projection.is_empty() {
            self.error(
                span,
                "field projections are not supported by the Cranelift backend yet",
            );
            return None;
        }
        match self.vars.get(place.local.0 as usize).copied().flatten() {
            Some(var) => Some(self.builder.use_var(var)),
            None => None,
        }
    }

    fn assign(&mut self, place: &Place, value: Value, span: Span) {
        if !place.projection.is_empty() {
            self.error(
                span,
                "field projections are not supported by the Cranelift backend yet",
            );
            return;
        }
        if let Some(var) = self.vars.get(place.local.0 as usize).copied().flatten() {
            self.builder.def_var(var, value);
        }
    }

    fn constant(&mut self, value: &ConstValue, span: Span) -> Option<Value> {
        match value {
            ConstValue::Int(value) => Some(self.builder.ins().iconst(types::I64, *value)),
            ConstValue::Bool(value) => Some(
                self.builder
                    .ins()
                    .iconst(types::I8, i64::from(*value as u8)),
            ),
            ConstValue::Unit => None,
            ConstValue::Text(_) => {
                self.error(
                    span,
                    "`Text` values are not supported by the Cranelift backend yet",
                );
                None
            }
            ConstValue::Fn(id) => {
                let Some(Some(func_id)) = self.func_ids.get(id.0 as usize).copied() else {
                    self.internal_error(format!("function {} does not exist", id.0));
                    return None;
                };
                let func_ref = self.module.declare_func_in_func(func_id, self.builder.func);
                Some(self.builder.ins().func_addr(self.pointer, func_ref))
            }
        }
    }

    fn binary(&mut self, op: BinOp, left: Value, right: Value, span: Span) -> Option<Value> {
        use BinOp::*;
        Some(match op {
            Add | Sub | Mul => {
                let (value, overflow) = match op {
                    Add => self.builder.ins().sadd_overflow(left, right),
                    Sub => self.builder.ins().ssub_overflow(left, right),
                    _ => self.builder.ins().smul_overflow(left, right),
                };
                self.guard(overflow, runtime::ERROR_OVERFLOW, span);
                value
            }
            Div | Rem => {
                self.guard_division(left, right, span);
                if op == Div {
                    self.builder.ins().sdiv(left, right)
                } else {
                    self.builder.ins().srem(left, right)
                }
            }
            Eq => self.builder.ins().icmp(IntCC::Equal, left, right),
            Ne => self.builder.ins().icmp(IntCC::NotEqual, left, right),
            Lt => self.builder.ins().icmp(IntCC::SignedLessThan, left, right),
            Le => self
                .builder
                .ins()
                .icmp(IntCC::SignedLessThanOrEqual, left, right),
            Gt => self
                .builder
                .ins()
                .icmp(IntCC::SignedGreaterThan, left, right),
            Ge => self
                .builder
                .ins()
                .icmp(IntCC::SignedGreaterThanOrEqual, left, right),
            And => self.builder.ins().band(left, right),
            Or => self.builder.ins().bor(left, right),
        })
    }

    fn unary(&mut self, op: UnOp, value: Value, span: Span) -> Option<Value> {
        Some(match op {
            UnOp::Neg => {
                let is_min = self.builder.ins().icmp_imm_s(IntCC::Equal, value, i64::MIN);
                self.guard(is_min, runtime::ERROR_OVERFLOW, span);
                self.builder.ins().ineg(value)
            }
            UnOp::Not => self.builder.ins().icmp_imm_s(IntCC::Equal, value, 0),
        })
    }

    fn guard_division(&mut self, dividend: Value, divisor: Value, span: Span) {
        let is_zero = self.builder.ins().icmp_imm_s(IntCC::Equal, divisor, 0);
        self.guard(is_zero, runtime::ERROR_DIVISION_BY_ZERO, span);
        let is_minus_one = self.builder.ins().icmp_imm_s(IntCC::Equal, divisor, -1);
        let is_min = self
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, dividend, i64::MIN);
        let overflow = self.builder.ins().band(is_minus_one, is_min);
        self.guard(overflow, runtime::ERROR_OVERFLOW, span);
    }

    /// Emits `if failed { report; return zeros }` and continues in a new block.
    fn guard(&mut self, failed: Value, code: i32, span: Span) {
        let trap_block = self.builder.create_block();
        let continue_block = self.builder.create_block();
        self.builder
            .ins()
            .brif(failed, trap_block, &[], continue_block, &[]);
        self.builder.switch_to_block(trap_block);
        self.emit_runtime_error(code, span);
        self.builder.ins().jump(self.error_return, &[]);
        self.builder.switch_to_block(continue_block);
    }

    fn emit_runtime_error(&mut self, code: i32, span: Span) {
        let error_fn = self
            .module
            .declare_func_in_func(self.runtime.error, self.builder.func);
        let code = self.builder.ins().iconst(types::I64, i64::from(code));
        let function = self
            .builder
            .ins()
            .iconst(types::I64, i64::from(self.fn_id.0));
        let start = self.builder.ins().iconst(types::I64, i64::from(span.start));
        let end = self.builder.ins().iconst(types::I64, i64::from(span.end));
        self.builder
            .ins()
            .call(error_fn, &[code, function, start, end]);
    }

    fn translate_call(
        &mut self,
        destination: &Place,
        callee: &Operand,
        args: &[Operand],
        span: Span,
    ) {
        let Some(callee_value) = self.operand(callee, span) else {
            return;
        };
        let Some(MirType::Fn { params, ret }) = self.operand_type(callee) else {
            self.error(
                span,
                "indirect call of a non-function value is not supported by the Cranelift backend yet",
            );
            return;
        };
        let signature = match make_signature(self.call_conv, self.pointer, &params, &ret) {
            Ok(signature) => signature,
            Err(error) => {
                self.errors.push(CodegenError {
                    file: Some(self.function.file.clone()),
                    span: Some(span),
                    message: error.message,
                });
                return;
            }
        };
        let signature_ref = self.builder.import_signature(signature);

        let mut machine_args = Vec::new();
        for arg in args {
            let nothing = self
                .operand_type(arg)
                .is_some_and(|ty| matches!(machine_type(self.pointer, &ty), MachineType::Nothing));
            if nothing {
                continue;
            }
            if let Some(value) = self.operand(arg, span) {
                machine_args.push(value);
            }
        }

        let call = self
            .builder
            .ins()
            .call_indirect(signature_ref, callee_value, &machine_args);
        let results = self.builder.inst_results(call).to_vec();
        if let Some(result) = results.first() {
            self.assign(destination, *result, span);
        }
        self.guard_pending_error();
    }

    fn guard_pending_error(&mut self) {
        let pending_fn = self
            .module
            .declare_func_in_func(self.runtime.pending, self.builder.func);
        let call = self.builder.ins().call(pending_fn, &[]);
        let value = self.builder.inst_results(call)[0];
        let failed = self.builder.ins().icmp_imm_s(IntCC::NotEqual, value, 0);
        let continue_block = self.builder.create_block();
        self.builder
            .ins()
            .brif(failed, self.error_return, &[], continue_block, &[]);
        self.builder.switch_to_block(continue_block);
    }

    fn operand_type(&self, operand: &Operand) -> Option<MirType> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                if !place.projection.is_empty() {
                    return None;
                }
                self.function
                    .locals
                    .get(place.local.0 as usize)
                    .map(|local| local.ty.clone())
            }
            Operand::Const(value) => Some(match value {
                ConstValue::Int(_) => MirType::Int,
                ConstValue::Bool(_) => MirType::Bool,
                ConstValue::Text(_) => MirType::Text,
                ConstValue::Unit => MirType::Unit,
                ConstValue::Fn(id) => {
                    let function = self.program.functions.get(id.0 as usize)?;
                    let params = function
                        .params
                        .iter()
                        .map(|param| function.locals[param.0 as usize].ty.clone())
                        .collect();
                    MirType::fn_type(params, function.ret_ty.clone())
                }
            }),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::interp::{InterpreterConfig, interpret};
    use crate::mir::validate::validate;
    use crate::test_support::compile_to_mir;

    fn compile_source(source: &str) -> CompileOutput {
        let program = compile_to_mir(source);
        let validated = validate(&program).expect("valid MIR");
        compile(validated)
    }

    fn compiled(source: &str) -> CompiledProgram {
        match compile_source(source).result {
            Ok(program) => program,
            Err(errors) => panic!("native compilation failed for {source:?}: {errors:?}"),
        }
    }

    fn run_both(
        source: &str,
    ) -> (
        Result<RuntimeValue, RuntimeError>,
        Result<RuntimeValue, RuntimeError>,
    ) {
        let program = compile_to_mir(source);
        let interpreted = {
            let validated = validate(&program).expect("valid MIR");
            interpret(validated, InterpreterConfig::default()).value
        };
        let native = compiled(source).run();
        (interpreted, native)
    }

    /// The differential oracle: both engines must agree on values, and on
    /// error category, span and file for runtime errors.
    #[track_caller]
    fn assert_agree(source: &str) {
        let (interpreted, native) = run_both(source);
        match (&interpreted, &native) {
            (Ok(left), Ok(right)) => assert_eq!(left, right, "value disagreement for {source:?}"),
            (Err(left), Err(right)) => {
                assert_eq!(
                    left.kind, right.kind,
                    "error kind disagreement for {source:?}"
                );
                assert_eq!(
                    left.span, right.span,
                    "error span disagreement for {source:?}"
                );
                assert_eq!(
                    left.file, right.file,
                    "error file disagreement for {source:?}"
                );
            }
            _ => panic!(
                "engines disagree for {source:?}: interpreter {interpreted:?}, native {native:?}"
            ),
        }
    }

    #[test]
    fn arithmetic_agrees() {
        for source in [
            "fn main() -> Int { 2 + 3 * 4 }",
            "fn main() -> Int { (2 + 3) * 4 }",
            "fn main() -> Int { 7 / 2 }",
            "fn main() -> Int { 7 % 2 }",
            "fn main() -> Int { -5 + 2 }",
        ] {
            assert_agree(source);
        }
    }

    #[test]
    fn boolean_logic_agrees() {
        assert_agree("fn main() -> Bool { true && !false }");
        assert_agree("fn main() -> Bool { false || true }");
        assert_agree("fn main() -> Bool { !(true && false) }");
    }

    #[test]
    fn comparisons_agree() {
        assert_agree("fn main() -> Bool { 3 < 4 }");
        assert_agree("fn main() -> Bool { 3 == 4 }");
        assert_agree("fn main() -> Bool { 3 >= 3 }");
        assert_agree("fn main() -> Bool { 3 != 4 }");
    }

    #[test]
    fn function_calls_agree() {
        assert_agree("fn add(a: Int, b: Int) -> Int { a + b } fn main() -> Int { add(2, 3) }");
    }

    #[test]
    fn nested_and_recursive_calls_agree() {
        assert_agree(
            "fn fib(n: Int) -> Int { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } } \
             fn main() -> Int { fib(10) }",
        );
    }

    #[test]
    fn branches_agree() {
        assert_agree("fn main() -> Int { if true { 1 } else { 2 } }");
        assert_agree("fn main() -> Int { if false { 1 } else { 2 } }");
        assert_agree("fn main() -> Int { if false { 1; }; 3 }");
    }

    #[test]
    fn loops_agree() {
        assert_agree("fn main() -> Int { let mut i = 0; while i < 3 { break; }; 7 }");
        assert_agree("fn main() -> Int { while false { }; 5 }");
    }

    #[test]
    fn consts_and_fn_values_agree() {
        assert_agree("const A: Int = 5; fn main() -> Int { A + 1 }");
        assert_agree(
            "fn add(a: Int, b: Int) -> Int { a + b } fn main() -> Int { let f = add; f(1, 2) }",
        );
    }

    #[test]
    fn early_return_agrees() {
        assert_agree(
            "fn f(x: Int) -> Int { if x > 0 { return 1; }; 2 } \
             fn main() -> Int { f(1) + f(-1) }",
        );
    }

    #[test]
    fn division_by_zero_agrees() {
        assert_agree("fn main() -> Int { 1 / 0 }");
        assert_agree("fn main() -> Int { 1 % 0 }");
    }

    #[test]
    fn overflow_agrees() {
        assert_agree("fn main() -> Int { 9223372036854775807 + 1 }");
        assert_agree("fn main() -> Int { -9223372036854775807 - 2 }");
        assert_agree("fn main() -> Int { 9223372036854775807 * 2 }");
        assert_agree("fn main() -> Int { -9223372036854775807 - 1 }"); // i64::MIN
        assert_agree("fn main() -> Int { (-9223372036854775807 - 1) / -1 }");
        assert_agree("fn main() -> Int { (-9223372036854775807 - 1) % -1 }");
    }

    fn next(seed: &mut u64) -> u64 {
        *seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *seed >> 33
    }

    fn gen_expr(seed: &mut u64, depth: u32) -> String {
        if depth == 0 {
            return format!("{}", next(seed) % 101);
        }
        match next(seed) % 6 {
            0 => format!(
                "({} + {})",
                gen_expr(seed, depth - 1),
                gen_expr(seed, depth - 1)
            ),
            1 => format!(
                "({} - {})",
                gen_expr(seed, depth - 1),
                gen_expr(seed, depth - 1)
            ),
            2 => format!(
                "({} * {})",
                gen_expr(seed, depth - 1),
                gen_expr(seed, depth - 1)
            ),
            3 => format!(
                "({} / {})",
                gen_expr(seed, depth - 1),
                gen_expr(seed, depth - 1)
            ),
            4 => format!(
                "({} % {})",
                gen_expr(seed, depth - 1),
                gen_expr(seed, depth - 1)
            ),
            _ => format!("(-{})", gen_expr(seed, depth - 1)),
        }
    }

    #[test]
    fn randomized_arithmetic_agrees() {
        let mut seed = 0x5eed_u64;
        for _ in 0..15 {
            let expr = gen_expr(&mut seed, 3);
            let source = format!("fn main() -> Int {{ {expr} }}");
            assert_agree(&source);
        }
    }

    #[test]
    fn match_agrees() {
        assert_agree(
            "fn pick(x: Int) -> Int { match x { 0 => 10, 1 => 20, _ => 30 } } \
             fn main() -> Int { pick(1) + pick(5) }",
        );
        assert_agree(
            "fn pick(b: Bool) -> Int { match b { true => 1, false => 2 } } \
             fn main() -> Int { pick(true) * 10 + pick(false) }",
        );
    }

    #[test]
    fn generic_functions_agree() {
        assert_agree(
            "fn identity<T>(x: T) -> T { x } \
             fn main() -> Int { identity(42) }",
        );
        assert_agree(
            "fn identity<T>(x: T) -> T { x } \
             fn main() -> Bool { identity(true) }",
        );
        assert_agree(
            "fn first<T, U>(a: T, b: U) -> T { a } \
             fn main() -> Int { first(1, true) }",
        );
        assert_agree(
            "fn count_down<T>(x: T, n: Int) -> Int { \
                 if n == 0 { 0 } else { count_down(x, n - 1) + 1 } } \
             fn main() -> Int { count_down(true, 5) }",
        );
    }

    #[test]
    fn text_is_rejected() {
        let output = compile_source("fn main() -> Text { \"hi\" }");
        match output.result {
            Ok(_) => panic!("Text must be rejected by the Cranelift backend"),
            Err(errors) => assert!(
                errors
                    .iter()
                    .any(|error| error.message.contains("not supported")),
                "{errors:?}"
            ),
        }
    }

    #[test]
    fn entry_point_with_arguments_is_rejected() {
        let output = compile_source("fn main(x: Int) -> Int { x }");
        match output.result {
            Ok(_) => panic!("an entry point with arguments must be rejected"),
            Err(errors) => assert!(
                errors
                    .iter()
                    .any(|error| error.message.contains("must take no arguments")),
                "{errors:?}"
            ),
        }
    }

    #[test]
    fn missing_entry_point_is_rejected() {
        let output = compile_source("fn helper() -> Int { 1 }");
        match output.result {
            Ok(_) => panic!("a program without `main` must be rejected"),
            Err(errors) => assert!(
                errors
                    .iter()
                    .any(|error| error.message.contains("no entry point")),
                "{errors:?}"
            ),
        }
    }

    #[test]
    fn clif_contains_expected_instructions() {
        let output = compile_source("fn main(c: Bool) -> Int { if c { 1 + 2 } else { 3 * 4 } }");
        let clif = output.clif;
        for needle in ["sadd_overflow", "smul_overflow", "brif", "return"] {
            assert!(clif.contains(needle), "missing `{needle}` in:\n{clif}");
        }
    }

    #[test]
    fn clif_contains_call_instructions() {
        let output = compile_source(
            "fn add(a: Int, b: Int) -> Int { a + b } fn main() -> Int { add(1, 2) }",
        );
        let clif = output.clif;
        for needle in ["func_addr", "call_indirect"] {
            assert!(clif.contains(needle), "missing `{needle}` in:\n{clif}");
        }
    }

    #[test]
    fn clif_rendering_is_deterministic() {
        let source = "fn main(c: Bool) -> Int { if c { 1 } else { 2 } }";
        let first = compile_source(source).clif;
        let second = compile_source(source).clif;
        assert_eq!(first, second);
    }
}
