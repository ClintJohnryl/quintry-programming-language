//! Cranelift JIT backend.
//!
//! Consumes only validated MIR. The MIR interpreter remains the semantic
//! reference; this backend must agree with it, and differential tests enforce
//! that.
//!
//! # Supported subset (M6.5)
//!
//! - Scalars: `Int` (i64), `Bool` (i8, 0/1), `Unit`, function references and
//!   references as opaque pointer-sized values.
//! - Aggregates: tuples, structs and enums (including generic instances after
//!   monomorphization) with the layout documented in
//!   `docs/REPRESENTATION.md`.
//!
//! `Text` has no native runtime representation yet and is rejected with a
//! structured error, never miscompiled.
//!
//! # Internal calling convention (not a stable external guarantee)
//!
//! SystemV on x86-64 Linux: scalars are passed directly, `Unit` occupies no
//! machine slot, aggregates are passed by pointer, and aggregate returns use
//! a hidden `sret` pointer as the first parameter. This ABI is internal to the
//! compiler and may change freely.
//!
//! # Runtime errors
//!
//! Trapping operations call `quintry_rt_error(code, fn, start, end)` and jump
//! to a per-function error exit that returns zero values. After every call,
//! generated code calls `quintry_rt_pending_error()` and propagates non-zero
//! results upward. The driver inspects the recorded error after `main`
//! returns, which keeps error behavior identical to the interpreter's.

use std::collections::{HashMap, HashSet};

use cranelift_codegen::Context;
use cranelift_codegen::ir::{
    self, AbiParam, Block, InstBuilder, MemFlagsData, Signature, StackSlot, StackSlotData,
    StackSlotKind, TrapCode, Type, Value, condcodes::IntCC, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module, default_libcall_names};

use crate::diag::Span;
use crate::mir::interp::{RuntimeError, RuntimeErrorKind, Value as RuntimeValue};
use crate::mir::layout::{self, Layout};
use crate::mir::validate::ValidatedProgram;
use crate::mir::{
    AdtKind, AggregateKind, BinOp, BlockId, ConstValue, FnId, LocalId, MirFn, MirProgram, MirType,
    Operand, Place, Projection, Rvalue, Statement, StatementKind, Terminator, TerminatorKind, UnOp,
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
        // Dynamic Text of a previous run is no longer referenced.
        runtime::clear_text_arena();
        let raw = trampoline::invoke(self.entry, self.entry_signature);
        let value = match raw {
            trampoline::RawValue::Unit => RuntimeValue::Unit,
            trampoline::RawValue::Int(value) => RuntimeValue::Int(value),
            trampoline::RawValue::Bool(value) => RuntimeValue::Bool(value),
            trampoline::RawValue::Text(pointer) => {
                RuntimeValue::Text(trampoline::text_to_string(pointer))
            }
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
            runtime::ERROR_INVALID_INSTRUCTION => {
                RuntimeErrorKind::InvalidInstruction("invalid downcast in native code".to_string())
            }
            runtime::ERROR_INPUT => {
                RuntimeErrorKind::InvalidInstruction("failed to read standard input".to_string())
            }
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
    Text,
    Ptr,
}

// ---------------------------------------------------------------------------
// The one unsafe boundary
// ---------------------------------------------------------------------------

/// Invoking JIT-generated code has no safe Rust API. This module is the only
/// place in the compiler allowed to use `unsafe`, and only for the function
/// pointer transmute and for reading a returned `Text` buffer; every other
/// module is `#![deny(unsafe_code)]`-checked.
#[allow(unsafe_code)]
mod trampoline {
    use super::EntrySignature;

    pub enum RawValue {
        Unit,
        Int(i64),
        Bool(bool),
        Text(*const u8),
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
            EntrySignature::Text => {
                // SAFETY: see the function documentation.
                let function: extern "C" fn() -> *const u8 =
                    unsafe { std::mem::transmute(address) };
                RawValue::Text(function())
            }
            EntrySignature::Ptr => {
                // SAFETY: see the function documentation.
                let function: extern "C" fn() -> *const u8 =
                    unsafe { std::mem::transmute(address) };
                RawValue::Ptr(function())
            }
        }
    }

    /// Reads a `Text` returned by JIT code.
    ///
    /// The pointer points into the JIT module's data or the Text arena, both
    /// of which outlive this call.
    #[allow(unsafe_code)]
    pub fn text_to_string(pointer: *const u8) -> String {
        // SAFETY: the entry point returned a live Text buffer.
        unsafe { super::runtime::text_to_string(pointer) }
    }
}

// ---------------------------------------------------------------------------
// Backend
// ---------------------------------------------------------------------------

pub(super) struct RuntimeFuncs {
    pub(super) error: FuncId,
    pub(super) pending: FuncId,
    pub(super) print_int: FuncId,
    pub(super) print_bool: FuncId,
    pub(super) print_text: FuncId,
    pub(super) text_eq: FuncId,
    pub(super) text_concat: FuncId,
    pub(super) input_text: FuncId,
    pub(super) int_to_text: FuncId,
    pub(super) bool_to_text: FuncId,
}

struct Backend {
    module: JITModule,
    pointer: Type,
    call_conv: CallConv,
    /// Indexed by [`FnId`].
    func_ids: Vec<Option<FuncId>>,
    signatures: Vec<Option<Signature>>,
    runtime: RuntimeFuncs,
    /// Interned `Text` literals, keyed by contents, in the JIT data section.
    text_data: HashMap<String, DataId>,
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
        jit_builder.symbol(
            "quintry_rt_print_int",
            runtime::quintry_rt_print_int as *const () as *const u8,
        );
        jit_builder.symbol(
            "quintry_rt_print_bool",
            runtime::quintry_rt_print_bool as *const () as *const u8,
        );
        jit_builder.symbol(
            "quintry_rt_print_text",
            runtime::quintry_rt_print_text as *const () as *const u8,
        );
        jit_builder.symbol(
            "quintry_rt_text_eq",
            runtime::quintry_rt_text_eq as *const () as *const u8,
        );
        jit_builder.symbol(
            "quintry_rt_text_concat",
            runtime::quintry_rt_text_concat as *const () as *const u8,
        );
        jit_builder.symbol(
            "quintry_rt_input_text",
            runtime::quintry_rt_input_text as *const () as *const u8,
        );
        jit_builder.symbol(
            "quintry_rt_int_to_text",
            runtime::quintry_rt_int_to_text as *const () as *const u8,
        );
        jit_builder.symbol(
            "quintry_rt_bool_to_text",
            runtime::quintry_rt_bool_to_text as *const () as *const u8,
        );
        let mut module = JITModule::new(jit_builder);

        let runtime = declare_runtime_functions(&mut module, call_conv, pointer)?;

        Ok(Backend {
            module,
            pointer,
            call_conv,
            func_ids: Vec::new(),
            signatures: Vec::new(),
            runtime,
            text_data: HashMap::new(),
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
            MirType::Text => EntrySignature::Text,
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
            match abi_signature(mir, self.call_conv, self.pointer, &params, &function.ret_ty) {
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
                &mut self.text_data,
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

pub(super) fn declare_runtime(
    module: &mut dyn Module,
    call_conv: CallConv,
    name: &str,
    params: &[Type],
    returns: Option<Type>,
) -> Result<FuncId, CodegenError> {
    let mut signature = Signature::new(call_conv);
    for param in params {
        signature.params.push(AbiParam::new(*param));
    }
    if let Some(returns) = returns {
        signature.returns.push(AbiParam::new(returns));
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

/// Declares every runtime function generated code may call. Shared by the JIT
/// backend (symbols from this process) and the AOT backend (resolved at link).
pub(super) fn declare_runtime_functions(
    module: &mut dyn Module,
    call_conv: CallConv,
    pointer: Type,
) -> Result<RuntimeFuncs, CodegenError> {
    let error = declare_runtime(
        module,
        call_conv,
        "quintry_rt_error",
        &[types::I64, types::I64, types::I64, types::I64],
        None,
    )?;
    let pending = declare_runtime(
        module,
        call_conv,
        "quintry_rt_pending_error",
        &[],
        Some(types::I64),
    )?;
    let print_int = declare_runtime(
        module,
        call_conv,
        "quintry_rt_print_int",
        &[types::I64, types::I64],
        None,
    )?;
    let print_bool = declare_runtime(
        module,
        call_conv,
        "quintry_rt_print_bool",
        &[types::I64, types::I64],
        None,
    )?;
    let print_text = declare_runtime(
        module,
        call_conv,
        "quintry_rt_print_text",
        &[pointer, types::I64],
        None,
    )?;
    let text_eq = declare_runtime(
        module,
        call_conv,
        "quintry_rt_text_eq",
        &[pointer, pointer],
        Some(types::I64),
    )?;
    let text_concat = declare_runtime(
        module,
        call_conv,
        "quintry_rt_text_concat",
        &[pointer, pointer],
        Some(pointer),
    )?;
    let input_text = declare_runtime(
        module,
        call_conv,
        "quintry_rt_input_text",
        &[],
        Some(pointer),
    )?;
    let int_to_text = declare_runtime(
        module,
        call_conv,
        "quintry_rt_int_to_text",
        &[types::I64],
        Some(pointer),
    )?;
    let bool_to_text = declare_runtime(
        module,
        call_conv,
        "quintry_rt_bool_to_text",
        &[types::I64],
        Some(pointer),
    )?;
    Ok(RuntimeFuncs {
        error,
        pending,
        print_int,
        print_bool,
        print_text,
        text_eq,
        text_concat,
        input_text,
        int_to_text,
        bool_to_text,
    })
}

// ---------------------------------------------------------------------------
// Type mapping and signatures
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum AbiType {
    /// Passed directly in a register (or as an SSA value).
    Scalar(Type),
    /// Passed indirectly: by pointer as an argument, through `sret` as a
    /// return value, and stored in memory as a local.
    Aggregate(Layout),
    /// `Unit`/`Never`: no machine value.
    Nothing,
}

/// Locals whose address is taken by a borrow: they must live in memory.
fn borrowed_locals(function: &MirFn) -> HashSet<LocalId> {
    let mut locals = HashSet::new();
    for block in &function.blocks {
        for statement in &block.statements {
            if let StatementKind::Assign(_, Rvalue::Ref { place, .. }) = &statement.kind {
                locals.insert(place.local);
            }
        }
    }
    locals
}

pub(super) fn abi_type(
    program: &MirProgram,
    pointer: Type,
    ty: &MirType,
) -> Result<AbiType, CodegenError> {
    match ty {
        MirType::Int => Ok(AbiType::Scalar(types::I64)),
        MirType::Bool => Ok(AbiType::Scalar(types::I8)),
        MirType::Unit | MirType::Never => Ok(AbiType::Nothing),
        // References are opaque pointers until borrow checking defines more.
        // `Text` is a pointer to a length-prefixed UTF-8 buffer.
        MirType::Fn { .. } | MirType::Ref { .. } | MirType::Text => Ok(AbiType::Scalar(pointer)),
        MirType::Tuple(_) | MirType::Adt(_) => layout::layout_of(program, ty)
            .map(AbiType::Aggregate)
            .map_err(|error| CodegenError::new(None, error.message)),
        MirType::Error => Err(CodegenError::new(
            None,
            "cannot generate code for an erroneous type",
        )),
    }
}

pub(super) fn abi_signature(
    program: &MirProgram,
    call_conv: CallConv,
    pointer: Type,
    params: &[MirType],
    ret: &MirType,
) -> Result<Signature, CodegenError> {
    let mut signature = Signature::new(call_conv);
    let ret_abi = abi_type(program, pointer, ret)?;
    if matches!(ret_abi, AbiType::Aggregate(_)) {
        // Hidden return pointer, first parameter.
        signature.params.push(AbiParam::new(pointer));
    }
    for param in params {
        match abi_type(program, pointer, param)? {
            AbiType::Scalar(ty) => signature.params.push(AbiParam::new(ty)),
            AbiType::Aggregate(_) => signature.params.push(AbiParam::new(pointer)),
            AbiType::Nothing => {}
        }
    }
    if let AbiType::Scalar(ty) = ret_abi {
        signature.returns.push(AbiParam::new(ty));
    }
    Ok(signature)
}

// ---------------------------------------------------------------------------
// Function translation
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
pub(super) fn translate_function(
    module: &mut dyn Module,
    ctx: &mut Context,
    builder_ctx: &mut FunctionBuilderContext,
    program: &MirProgram,
    fn_id: FnId,
    func_ids: &[Option<FuncId>],
    runtime: &RuntimeFuncs,
    pointer: Type,
    call_conv: CallConv,
    text_data: &mut HashMap<String, DataId>,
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
        text_data,
        blocks: Vec::new(),
        storage: Vec::new(),
        error_return,
        errors: Vec::new(),
    };
    translation.run()
}

struct Translation<'a, 'b, 'c> {
    module: &'a mut dyn Module,
    builder: FunctionBuilder<'b>,
    program: &'c MirProgram,
    function: &'c MirFn,
    fn_id: FnId,
    func_ids: &'c [Option<FuncId>],
    runtime: &'c RuntimeFuncs,
    pointer: Type,
    call_conv: CallConv,
    text_data: &'a mut HashMap<String, DataId>,
    blocks: Vec<Block>,
    storage: Vec<LocalStorage>,
    error_return: Block,
    errors: Vec<CodegenError>,
}

/// Where a MIR local lives.
#[derive(Clone, Copy)]
enum LocalStorage {
    /// `Unit`/`Never`: no storage.
    None,
    /// Scalar in an SSA variable.
    Scalar(Variable),
    /// Aggregate stored in a stack slot.
    Slot(StackSlot),
    /// Aggregate address held in an SSA variable (parameters, sret place).
    Pointer(Variable),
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

        // Storage for every local: scalars in SSA variables (unless their
        // address is taken), aggregates in stack slots (parameters and the
        // sret place are pointers instead).
        let borrowed = borrowed_locals(self.function);
        for index in 0..self.function.locals.len() {
            let ty = self.function.locals[index].ty.clone();
            let span = self.function.locals[index].span;
            let storage = match abi_type(self.program, self.pointer, &ty) {
                Ok(AbiType::Scalar(machine)) => {
                    if borrowed.contains(&LocalId(index as u32)) {
                        // A borrowed scalar needs an address, so it lives in
                        // memory instead of an SSA variable.
                        match layout::layout_of(self.program, &ty) {
                            Ok(layout) => LocalStorage::Slot(self.create_aggregate_slot(&layout)),
                            Err(error) => {
                                self.error(span, error.message);
                                LocalStorage::None
                            }
                        }
                    } else {
                        LocalStorage::Scalar(self.builder.declare_var(machine))
                    }
                }
                Ok(AbiType::Aggregate(layout)) => {
                    let is_parameter = (index == 0 && self.is_aggregate_return())
                        || self.function.params.contains(&LocalId(index as u32));
                    if is_parameter {
                        LocalStorage::Pointer(self.builder.declare_var(self.pointer))
                    } else {
                        LocalStorage::Slot(self.create_aggregate_slot(&layout))
                    }
                }
                Ok(AbiType::Nothing) => LocalStorage::None,
                Err(error) => {
                    self.error(span, error.message);
                    LocalStorage::None
                }
            };
            self.storage.push(storage);
        }

        let entry = self.blocks[0];
        self.builder.append_block_params_for_function_params(entry);

        for block_index in 0..self.function.blocks.len() {
            let block = self.blocks[block_index];
            self.builder.switch_to_block(block);

            if block_index == 0 {
                // Zero-initialize scalar locals. MIR can read uninitialized
                // locals in unreachable blocks, and Cranelift's SSA
                // construction requires a dominating definition; unreachable
                // values are never observed.
                for index in 0..self.storage.len() {
                    let LocalStorage::Scalar(var) = self.storage[index] else {
                        continue;
                    };
                    let Ok(AbiType::Scalar(machine)) =
                        abi_type(self.program, self.pointer, &self.function.locals[index].ty)
                    else {
                        continue;
                    };
                    let zero = self.builder.ins().iconst(machine, 0);
                    self.builder.def_var(var, zero);
                }

                // Bind parameters from the entry block's machine parameters.
                let entry_params = self.builder.block_params(entry).to_vec();
                let mut machine_index = 0;
                if self.is_aggregate_return() {
                    if let LocalStorage::Pointer(var) = self.storage[0] {
                        self.builder.def_var(var, entry_params[0]);
                    }
                    machine_index = 1;
                }
                for param in &self.function.params {
                    let ty = self.function.locals[param.0 as usize].ty.clone();
                    match abi_type(self.program, self.pointer, &ty) {
                        Ok(AbiType::Scalar(_)) => {
                            match self.storage[param.0 as usize] {
                                LocalStorage::Scalar(var) => {
                                    self.builder.def_var(var, entry_params[machine_index]);
                                }
                                LocalStorage::Slot(slot) => {
                                    let address =
                                        self.builder.ins().stack_addr(self.pointer, slot, 0);
                                    self.builder.ins().store(
                                        MemFlagsData::new(),
                                        entry_params[machine_index],
                                        address,
                                        0,
                                    );
                                }
                                _ => {}
                            }
                            machine_index += 1;
                        }
                        Ok(AbiType::Aggregate(_)) => {
                            if let LocalStorage::Pointer(var) = self.storage[param.0 as usize] {
                                self.builder.def_var(var, entry_params[machine_index]);
                            }
                            machine_index += 1;
                        }
                        _ => {}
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
        match abi_type(self.program, self.pointer, &self.function.ret_ty) {
            Ok(AbiType::Scalar(machine)) => vec![self.builder.ins().iconst(machine, 0)],
            _ => Vec::new(),
        }
    }

    fn is_aggregate_return(&self) -> bool {
        matches!(
            abi_type(self.program, self.pointer, &self.function.ret_ty),
            Ok(AbiType::Aggregate(_))
        )
    }

    fn create_aggregate_slot(&mut self, layout: &Layout) -> StackSlot {
        let size = layout.size.max(1) as u32;
        let align_shift = layout.align.max(1).trailing_zeros() as u8;
        self.builder.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            size,
            align_shift,
        ))
    }

    fn return_pointer(&mut self) -> Value {
        match self.storage.first().copied() {
            Some(LocalStorage::Pointer(var)) => self.builder.use_var(var),
            _ => {
                self.internal_error("the sret return place is not a pointer");
                self.builder.ins().iconst(self.pointer, 0)
            }
        }
    }

    fn translate_statement(&mut self, statement: &Statement) {
        let span = statement.span;
        if let StatementKind::Print { value, newline } = &statement.kind {
            let Some(rendered) = self.operand(value, span) else {
                return;
            };
            let (function, rendered) = match self.operand_type(value) {
                Some(MirType::Int) => (self.runtime.print_int, rendered),
                // `Bool` is an `i8` in the backend; the runtime takes `i64`.
                Some(MirType::Bool) => (
                    self.runtime.print_bool,
                    self.builder.ins().uextend(types::I64, rendered),
                ),
                Some(MirType::Text) => (self.runtime.print_text, rendered),
                Some(MirType::Error) | None => return,
                Some(other) => {
                    let text = self.program.type_text(&other);
                    self.errors.push(CodegenError::unsupported(
                        span,
                        format!("`print` does not support `{text}` natively yet"),
                    ));
                    return;
                }
            };
            let newline = self.builder.ins().iconst(types::I64, i64::from(*newline));
            let func = self
                .module
                .declare_func_in_func(function, self.builder.func);
            self.builder.ins().call(func, &[rendered, newline]);
            return;
        }
        let StatementKind::Assign(place, rvalue) = &statement.kind else {
            unreachable!("print statements return above")
        };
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
                // `Text` needs runtime helpers (content equality, allocation).
                if matches!(self.operand_type(lhs), Some(MirType::Text)) {
                    if let Some(value) = self.text_binary(*op, left, right) {
                        self.assign(place, value, span);
                    }
                    return;
                }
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
            Rvalue::Aggregate(kind, operands) => {
                self.translate_aggregate(place, kind, operands, span);
            }
            Rvalue::Input => {
                let function = self
                    .module
                    .declare_func_in_func(self.runtime.input_text, self.builder.func);
                let call = self.builder.ins().call(function, &[]);
                let result = self.builder.inst_results(call)[0];
                self.assign(place, result, span);
                self.guard_pending_error();
            }
            Rvalue::ToText(operand) => {
                let Some(value) = self.operand(operand, span) else {
                    return;
                };
                match self.operand_type(operand) {
                    // Text is already text: the identity rendering.
                    Some(MirType::Text) => self.assign(place, value, span),
                    Some(MirType::Int) => {
                        let function = self
                            .module
                            .declare_func_in_func(self.runtime.int_to_text, self.builder.func);
                        let call = self.builder.ins().call(function, &[value]);
                        let result = self.builder.inst_results(call)[0];
                        self.assign(place, result, span);
                    }
                    Some(MirType::Bool) => {
                        let wide = self.builder.ins().uextend(types::I64, value);
                        let function = self
                            .module
                            .declare_func_in_func(self.runtime.bool_to_text, self.builder.func);
                        let call = self.builder.ins().call(function, &[wide]);
                        let result = self.builder.inst_results(call)[0];
                        self.assign(place, result, span);
                    }
                    Some(MirType::Error) | None => {}
                    Some(other) => {
                        let text = self.program.type_text(&other);
                        self.errors.push(CodegenError::unsupported(
                            span,
                            format!("`to_string` does not support `{text}` natively yet"),
                        ));
                    }
                }
            }
            Rvalue::Discriminant(inner) => {
                if let Some((address, _)) = self.place_address(inner, span) {
                    let tag = self
                        .builder
                        .ins()
                        .load(types::I32, MemFlagsData::new(), address, 0);
                    let tag = self.builder.ins().uextend(types::I64, tag);
                    self.assign(place, tag, span);
                }
            }
            Rvalue::Ref {
                place: borrowed, ..
            } => {
                // Mutability is static; the runtime value is the address of
                // the borrowed place.
                if let Some((address, _)) = self.place_address(borrowed, span) {
                    self.assign(place, address, span);
                }
            }
            Rvalue::Call { callee, args } => self.translate_call(place, callee, args, span),
        }
    }

    fn translate_terminator(&mut self, terminator: &Terminator) {
        let span = terminator.span;
        match &terminator.kind {
            TerminatorKind::Return(operand) => {
                match abi_type(self.program, self.pointer, &self.function.ret_ty) {
                    Ok(AbiType::Aggregate(layout)) => {
                        // The value was already written into the sret place unless
                        // the operand is a different aggregate.
                        if let Some(operand) = operand
                            && !self.is_return_place_operand(operand)
                            && let Some(source) = self.operand(operand, span)
                        {
                            let destination = self.return_pointer();
                            self.copy_bytes(destination, 0, source, 0, layout.size);
                        }
                        self.builder.ins().return_(&[]);
                    }
                    _ => {
                        let values: Vec<Value> = match operand {
                            Some(operand) => self.operand(operand, span).into_iter().collect(),
                            None => Vec::new(),
                        };
                        self.builder.ins().return_(&values);
                    }
                }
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

    fn storage(&self, local: LocalId) -> LocalStorage {
        self.storage
            .get(local.0 as usize)
            .copied()
            .unwrap_or(LocalStorage::None)
    }

    fn read_place(&mut self, place: &Place, span: Span) -> Option<Value> {
        if place.projection.is_empty() {
            match self.storage(place.local) {
                LocalStorage::Scalar(var) | LocalStorage::Pointer(var) => {
                    return Some(self.builder.use_var(var));
                }
                LocalStorage::Slot(slot) => {
                    let address = self.builder.ins().stack_addr(self.pointer, slot, 0);
                    let ty = self.function.locals[place.local.0 as usize].ty.clone();
                    return match abi_type(self.program, self.pointer, &ty) {
                        Ok(AbiType::Scalar(machine)) => Some(self.builder.ins().load(
                            machine,
                            MemFlagsData::new(),
                            address,
                            0,
                        )),
                        _ => Some(address),
                    };
                }
                LocalStorage::None => return None,
            }
        }
        let (address, pointee) = self.place_address(place, span)?;
        match abi_type(self.program, self.pointer, &pointee) {
            Ok(AbiType::Scalar(machine)) => Some(self.builder.ins().load(
                machine,
                MemFlagsData::new(),
                address,
                0,
            )),
            Ok(AbiType::Aggregate(_)) => Some(address),
            Ok(AbiType::Nothing) => None,
            Err(error) => {
                self.error(span, error.message);
                None
            }
        }
    }

    fn assign(&mut self, place: &Place, value: Value, span: Span) {
        let Some(local_ty) = self
            .function
            .locals
            .get(place.local.0 as usize)
            .map(|local| local.ty.clone())
        else {
            return;
        };
        if place.projection.is_empty() {
            match self.storage(place.local) {
                LocalStorage::Scalar(var) => {
                    self.builder.def_var(var, value);
                    return;
                }
                LocalStorage::Pointer(var) => {
                    let destination = self.builder.use_var(var);
                    self.copy_whole(destination, value, &local_ty, span);
                    return;
                }
                LocalStorage::Slot(slot) => {
                    let destination = self.builder.ins().stack_addr(self.pointer, slot, 0);
                    self.copy_whole(destination, value, &local_ty, span);
                    return;
                }
                LocalStorage::None => return,
            }
        }
        let Some((address, pointee)) = self.place_address(place, span) else {
            return;
        };
        match abi_type(self.program, self.pointer, &pointee) {
            Ok(AbiType::Scalar(_)) => {
                self.builder
                    .ins()
                    .store(MemFlagsData::new(), value, address, 0);
            }
            Ok(AbiType::Aggregate(layout)) => {
                self.copy_bytes(address, 0, value, 0, layout.size);
            }
            _ => {}
        }
    }

    /// Stores an aggregate (or scalar) value into memory.
    fn copy_whole(&mut self, destination: Value, source: Value, ty: &MirType, span: Span) {
        match abi_type(self.program, self.pointer, ty) {
            Ok(AbiType::Aggregate(layout)) => {
                self.copy_bytes(destination, 0, source, 0, layout.size);
            }
            Ok(AbiType::Scalar(machine)) => {
                let _ = machine;
                self.builder
                    .ins()
                    .store(MemFlagsData::new(), source, destination, 0);
            }
            Ok(AbiType::Nothing) => {}
            Err(error) => self.error(span, error.message),
        }
    }

    /// Address and pointee type of a place that lives in memory.
    fn place_address(&mut self, place: &Place, span: Span) -> Option<(Value, MirType)> {
        let base_ty = self.function.locals.get(place.local.0 as usize)?.ty.clone();
        // A scalar local may live in a register; that value is only usable by
        // a leading `Deref`.
        let mut register_value: Option<Value> = None;
        let mut address: Option<Value> = match self.storage(place.local) {
            LocalStorage::Slot(slot) => Some(self.builder.ins().stack_addr(self.pointer, slot, 0)),
            LocalStorage::Pointer(var) => Some(self.builder.use_var(var)),
            LocalStorage::Scalar(var) => {
                register_value = Some(self.builder.use_var(var));
                None
            }
            LocalStorage::None => {
                self.error(span, "cannot take the address of this local");
                return None;
            }
        };
        let mut ty = base_ty;
        let mut variant: Option<u32> = None;
        for projection in &place.projection {
            match projection {
                Projection::Deref => {
                    let pointer = match address.take() {
                        Some(address) => {
                            self.builder
                                .ins()
                                .load(self.pointer, MemFlagsData::new(), address, 0)
                        }
                        None => match register_value.take() {
                            Some(value) => value,
                            None => {
                                self.error(span, "cannot dereference this place");
                                return None;
                            }
                        },
                    };
                    let MirType::Ref { inner, .. } = &ty else {
                        let rendered = self.program.type_text(&ty);
                        self.error(span, format!("cannot dereference `{rendered}`"));
                        return None;
                    };
                    ty = (**inner).clone();
                    address = Some(pointer);
                    variant = None;
                }
                Projection::Downcast(index) => {
                    let Some(current) = address else {
                        self.error(span, "downcast requires an addressable value");
                        return None;
                    };
                    if !matches!(ty, MirType::Adt(_)) {
                        self.error(span, "downcast requires an enum");
                        return None;
                    }
                    self.check_downcast(current, *index, span);
                    variant = Some(*index);
                }
                Projection::Field(index) => {
                    let Some(current) = address else {
                        self.error(span, "field access on a value that is not in memory");
                        return None;
                    };
                    let computed: Result<(u64, MirType), String> = match &ty {
                        MirType::Tuple(elems) => match elems.get(*index as usize) {
                            Some(field) => layout::fields_offset(self.program, elems, *index)
                                .map(|offset| (offset, field.clone()))
                                .map_err(|error| error.message),
                            None => Err(format!("field index {index} is out of bounds")),
                        },
                        MirType::Adt(adt) => {
                            let info = &self.program.adts[adt.0 as usize];
                            match info.kind {
                                AdtKind::Struct => match info.fields.get(*index as usize) {
                                    Some(field) => {
                                        layout::fields_offset(self.program, &info.fields, *index)
                                            .map(|offset| (offset, field.clone()))
                                            .map_err(|error| error.message)
                                    }
                                    None => Err(format!("field index {index} is out of bounds")),
                                },
                                AdtKind::Enum => match variant {
                                    Some(variant_index) => {
                                        match info.variants[variant_index as usize]
                                            .fields
                                            .get(*index as usize)
                                        {
                                            Some(field) => layout::variant_field_offset(
                                                self.program,
                                                *adt,
                                                variant_index,
                                                *index,
                                            )
                                            .map(|offset| (offset, field.clone()))
                                            .map_err(|error| error.message),
                                            None => {
                                                Err(format!("field index {index} is out of bounds"))
                                            }
                                        }
                                    }
                                    None => {
                                        Err("enum field access requires a downcast".to_string())
                                    }
                                },
                            }
                        }
                        _ => Err("field access requires an aggregate type".to_string()),
                    };
                    match computed {
                        Ok((offset, field_ty)) => {
                            address = Some(if offset != 0 {
                                let offset = self.builder.ins().iconst(types::I64, offset as i64);
                                self.builder.ins().iadd(current, offset)
                            } else {
                                current
                            });
                            ty = field_ty;
                            variant = None;
                        }
                        Err(message) => {
                            self.error(span, message);
                            return None;
                        }
                    }
                }
            }
        }
        match address {
            Some(address) => Some((address, ty)),
            None => {
                self.error(span, "cannot take the address of this local");
                None
            }
        }
    }

    /// Defensive discriminant check: a downcast only reads the payload if
    /// the runtime variant matches, trapping otherwise (like the
    /// interpreter).
    fn check_downcast(&mut self, address: Value, expected: u32, span: Span) {
        let tag = self
            .builder
            .ins()
            .load(types::I32, MemFlagsData::new(), address, 0);
        let expected_value = self.builder.ins().iconst(types::I32, i64::from(expected));
        let matches = self.builder.ins().icmp(IntCC::Equal, tag, expected_value);
        let trap_block = self.builder.create_block();
        let continue_block = self.builder.create_block();
        self.builder
            .ins()
            .brif(matches, continue_block, &[], trap_block, &[]);
        self.builder.switch_to_block(trap_block);
        self.emit_runtime_error(runtime::ERROR_INVALID_INSTRUCTION, span);
        self.builder.ins().jump(self.error_return, &[]);
        self.builder.switch_to_block(continue_block);
    }

    /// Copies `size` bytes between two addresses, word-wise. Used instead of a
    /// `memcpy` runtime dependency; padding bytes are copied but never
    /// interpreted.
    fn copy_bytes(
        &mut self,
        destination: Value,
        destination_offset: u32,
        source: Value,
        source_offset: u32,
        size: u64,
    ) {
        let mut offset = 0u64;
        while offset + 8 <= size {
            let value = self.builder.ins().load(
                types::I64,
                MemFlagsData::new(),
                source,
                (u64::from(source_offset) + offset) as i32,
            );
            self.builder.ins().store(
                MemFlagsData::new(),
                value,
                destination,
                (u64::from(destination_offset) + offset) as i32,
            );
            offset += 8;
        }
        if offset + 4 <= size {
            let value = self.builder.ins().load(
                types::I32,
                MemFlagsData::new(),
                source,
                (u64::from(source_offset) + offset) as i32,
            );
            self.builder.ins().store(
                MemFlagsData::new(),
                value,
                destination,
                (u64::from(destination_offset) + offset) as i32,
            );
            offset += 4;
        }
        if offset + 2 <= size {
            let value = self.builder.ins().load(
                types::I16,
                MemFlagsData::new(),
                source,
                (u64::from(source_offset) + offset) as i32,
            );
            self.builder.ins().store(
                MemFlagsData::new(),
                value,
                destination,
                (u64::from(destination_offset) + offset) as i32,
            );
            offset += 2;
        }
        if offset < size {
            let value = self.builder.ins().load(
                types::I8,
                MemFlagsData::new(),
                source,
                (u64::from(source_offset) + offset) as i32,
            );
            self.builder.ins().store(
                MemFlagsData::new(),
                value,
                destination,
                (u64::from(destination_offset) + offset) as i32,
            );
        }
    }

    fn translate_aggregate(
        &mut self,
        destination: &Place,
        kind: &AggregateKind,
        operands: &[Operand],
        span: Span,
    ) {
        let Some((address, ty)) = self.place_address(destination, span) else {
            return;
        };
        match kind {
            AggregateKind::Tuple => {
                let MirType::Tuple(elems) = &ty else {
                    self.error(span, "tuple aggregate into a non-tuple place");
                    return;
                };
                let elems = elems.clone();
                for (index, operand) in operands.iter().enumerate() {
                    let Some(field_ty) = elems.get(index).cloned() else {
                        break;
                    };
                    let offset = layout::fields_offset(self.program, &elems, index as u32);
                    let Some(offset) = self.layout_offset(offset, span) else {
                        return;
                    };
                    self.store_operand_at(address, offset, &field_ty, operand, span);
                }
            }
            AggregateKind::Struct { adt } => {
                let fields = self.program.adts[adt.0 as usize].fields.clone();
                for (index, operand) in operands.iter().enumerate() {
                    let Some(field_ty) = fields.get(index).cloned() else {
                        break;
                    };
                    let offset = layout::fields_offset(self.program, &fields, index as u32);
                    let Some(offset) = self.layout_offset(offset, span) else {
                        return;
                    };
                    self.store_operand_at(address, offset, &field_ty, operand, span);
                }
            }
            AggregateKind::Enum { adt, variant } => {
                let tag = self.builder.ins().iconst(types::I32, i64::from(*variant));
                self.builder
                    .ins()
                    .store(MemFlagsData::new(), tag, address, 0);
                let fields = self.program.adts[adt.0 as usize].variants[*variant as usize]
                    .fields
                    .clone();
                for (index, operand) in operands.iter().enumerate() {
                    let Some(field_ty) = fields.get(index).cloned() else {
                        break;
                    };
                    let offset =
                        layout::variant_field_offset(self.program, *adt, *variant, index as u32);
                    let Some(offset) = self.layout_offset(offset, span) else {
                        return;
                    };
                    self.store_operand_at(address, offset, &field_ty, operand, span);
                }
            }
        }
    }

    fn store_operand_at(
        &mut self,
        address: Value,
        offset: u64,
        ty: &MirType,
        operand: &Operand,
        span: Span,
    ) {
        let Some(value) = self.operand(operand, span) else {
            return;
        };
        match abi_type(self.program, self.pointer, ty) {
            Ok(AbiType::Scalar(_)) => {
                self.builder
                    .ins()
                    .store(MemFlagsData::new(), value, address, offset as i32);
            }
            Ok(AbiType::Aggregate(layout)) => {
                self.copy_bytes(address, offset as u32, value, 0, layout.size);
            }
            Ok(AbiType::Nothing) => {}
            Err(error) => self.error(span, error.message),
        }
    }

    fn is_return_place_operand(&self, operand: &Operand) -> bool {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                place.local == LocalId(0) && place.projection.is_empty()
            }
            Operand::Const(_) => false,
        }
    }

    fn layout_offset(
        &mut self,
        result: Result<u64, layout::LayoutError>,
        span: Span,
    ) -> Option<u64> {
        match result {
            Ok(offset) => Some(offset),
            Err(error) => {
                self.error(span, error.message);
                None
            }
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
            ConstValue::Text(text) => self.text_literal(text, span),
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

    /// Interns a `Text` literal in the JIT data section (header + UTF-8 bytes)
    /// and returns its address.
    fn text_literal(&mut self, text: &str, span: Span) -> Option<Value> {
        if let Some(data) = self.text_data.get(text).copied() {
            let value = self.module.declare_data_in_func(data, self.builder.func);
            return Some(self.builder.ins().symbol_value(self.pointer, value));
        }
        let name = format!("quintry_text_{}", self.text_data.len());
        let data = match self
            .module
            .declare_data(&name, Linkage::Local, false, false)
        {
            Ok(data) => data,
            Err(error) => {
                self.error(span, format!("cannot declare text data: {error}"));
                return None;
            }
        };
        let mut bytes = Vec::with_capacity(runtime::TEXT_HEADER_SIZE + text.len());
        bytes.extend_from_slice(&(text.len() as u64).to_le_bytes());
        bytes.extend_from_slice(text.as_bytes());
        let mut description = DataDescription::new();
        description.define(bytes.into_boxed_slice());
        description.set_align(8);
        if let Err(error) = self.module.define_data(data, &description) {
            self.error(span, format!("cannot define text data: {error}"));
            return None;
        }
        self.text_data.insert(text.to_string(), data);
        let value = self.module.declare_data_in_func(data, self.builder.func);
        Some(self.builder.ins().symbol_value(self.pointer, value))
    }

    /// `Text` operations that cannot be a plain machine instruction:
    /// concatenation allocates, equality compares contents.
    fn text_binary(&mut self, op: BinOp, left: Value, right: Value) -> Option<Value> {
        match op {
            BinOp::Add => {
                let function = self
                    .module
                    .declare_func_in_func(self.runtime.text_concat, self.builder.func);
                let call = self.builder.ins().call(function, &[left, right]);
                self.builder.inst_results(call).first().copied()
            }
            BinOp::Eq | BinOp::Ne => {
                let function = self
                    .module
                    .declare_func_in_func(self.runtime.text_eq, self.builder.func);
                let call = self.builder.ins().call(function, &[left, right]);
                let result = self.builder.inst_results(call)[0];
                let compared = self.builder.ins().ireduce(types::I8, result);
                if op == BinOp::Ne {
                    let one = self.builder.ins().iconst(types::I8, 1);
                    Some(self.builder.ins().bxor(compared, one))
                } else {
                    Some(compared)
                }
            }
            _ => {
                self.internal_error(format!("`{}` is not a Text operation", op.symbol()));
                None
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
        let signature =
            match abi_signature(self.program, self.call_conv, self.pointer, &params, &ret) {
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
        // Hidden return pointer first.
        if matches!(
            abi_type(self.program, self.pointer, &ret),
            Ok(AbiType::Aggregate(_))
        ) {
            match self.place_address(destination, span) {
                Some((address, _)) => machine_args.push(address),
                None => return,
            }
        }
        for arg in args {
            let nothing = self.operand_type(arg).is_some_and(|ty| {
                matches!(
                    abi_type(self.program, self.pointer, &ty),
                    Ok(AbiType::Nothing)
                )
            });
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
        if matches!(
            abi_type(self.program, self.pointer, &ret),
            Ok(AbiType::Scalar(_))
        ) && let Some(result) = results.first()
        {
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
                let base = &self.function.locals.get(place.local.0 as usize)?.ty;
                match layout::project_type(self.program, base, &place.projection) {
                    Ok((ty, _)) => Some(ty),
                    Err(_) => None,
                }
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
    fn ergonomic_syntax_agrees() {
        for source in [
            "fn main() -> Int { let mut sum = 0; for i in 0..5 { sum += i; }; sum }",
            "fn main() -> Int { let mut sum = 0; for i in 0..=5 { sum += i; }; sum }",
            "fn main() -> Int { let mut n = 0; \
             for i in 9223372036854775806..=9223372036854775807 { n += 1; }; n }",
            "fn main() -> Int { let mut sum = 0; for i in 3..3 { sum += i; }; sum }",
            "fn main() -> Int { let mut sum = 0; \
             for i in 0..10 { if i == 2 { continue; }; if i == 5 { break; }; sum += i; }; sum }",
            "fn main() -> Int { let mut n = 3; let mut count = 0; \
             for i in 0..n { n -= 1; count += 1; }; count }",
            "fn main() -> Int { let mut i = 0; loop { i += 1; if i == 3 { break; }; }; i }",
            "fn main() -> Int { let mut x = 10; x += 5; x -= 3; x *= 2; x /= 4; x %= 4; x }",
            "enum O { S(Int), N } fn main() -> Int { let mut o = O::S(3); let mut total = 0; \
             while let O::S(n) = o { total += n; o = O::N; }; \
             if let O::S(n) = o { total += n; } else { total += 10; }; total }",
            // `continue` binds to the inner loop only.
            "fn main() -> Int { let mut sum = 0; for i in 0..3 { \
             for j in 0..3 { if j == 1 { continue; }; sum += i * 10 + j; }; }; sum }",
            // `for` survives monomorphization.
            "fn sum_to<T>(n: Int) -> Int { let mut sum = 0; \
             for i in 0..n { sum += i; }; sum } fn main() -> Int { sum_to::<Bool>(5) }",
        ] {
            assert_agree(source);
        }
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
    fn text_values_agree() {
        for source in [
            "fn main() -> Text { \"hi\" }",
            // UTF-8 content survives the round trip.
            "fn main() -> Text { \"héllo → 世界\" }",
            // Empty text has a zero-length payload.
            "fn main() -> Text { \"\" }",
        ] {
            assert_agree(source);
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

    #[test]
    fn structs_agree() {
        assert_agree(
            "struct P { x: Int, y: Int } \
             fn sum(p: P) -> Int { p.x + p.y } \
             fn main() -> Int { let p = P { x: 3, y: 4 }; sum(p) }",
        );
        assert_agree(
            "struct Inner { v: Int } struct Outer { inner: Inner } \
             fn main() -> Int { let o = Outer { inner: Inner { v: 9 } }; o.inner.v }",
        );
        assert_agree(
            "struct Empty { } fn make() -> Empty { Empty { } } \
             fn main() -> Int { let e = make(); 1 }",
        );
        assert_agree(
            "struct P { x: Int } fn make(x: Int) -> P { P { x: x } } \
             fn main() -> Int { make(5).x }",
        );
    }

    #[test]
    fn enums_agree() {
        assert_agree(
            "enum E { A, B(Int) } \
             fn pick(e: E) -> Int { match e { E::A => 1, E::B(n) => n } } \
             fn main() -> Int { pick(E::B(5)) + pick(E::A) }",
        );
        assert_agree(
            "enum E { A(Bool), B(Int, Int) } \
             fn f(e: E) -> Int { \
                 match e { E::A(b) => if b { 1 } else { 0 }, E::B(x, y) => x + y } } \
             fn main() -> Int { f(E::A(true)) + f(E::B(2, 3)) }",
        );
        assert_agree(
            "enum Option { Some(Int), None } \
             fn unwrap_or(o: Option, fallback: Int) -> Int { \
                 match o { Option::Some(v) => v, Option::None => fallback } } \
             fn main() -> Int { unwrap_or(Option::Some(7), 0) + unwrap_or(Option::None, 1) }",
        );
    }

    #[test]
    fn generic_aggregates_agree() {
        assert_agree(
            "struct Pair<T, U> { first: T, second: U } \
             fn main() -> Int { let p = Pair { first: 1, second: true }; p.first }",
        );
        assert_agree(
            "struct Pair<T> { first: T, second: T } \
             fn second<T>(p: Pair<T>) -> T { p.second } \
             fn main() -> Int { second(Pair { first: 1, second: 2 }) }",
        );
        assert_agree(
            "enum Option<T> { Some(T), None } \
             fn unwrap_or<T>(o: Option<T>, fallback: T) -> T { \
                 match o { Option::Some(v) => v, Option::None => fallback } } \
             fn main() -> Int { \
                 let a = unwrap_or(Option::Some(3), 0); \
                 let b = if unwrap_or(Option::Some(true), false) { 1 } else { 0 }; \
                 a + b }",
        );
    }

    #[test]
    fn aggregate_abi_agrees() {
        // Multiple aggregate parameters mixed with scalars.
        assert_agree(
            "struct P { x: Int, y: Int } \
             fn dot(a: P, b: P, scale: Int) -> Int { (a.x * b.x + a.y * b.y) * scale } \
             fn main() -> Int { dot(P { x: 1, y: 2 }, P { x: 3, y: 4 }, 2) }",
        );
        // Aggregate returns fed into other aggregate functions.
        assert_agree(
            "struct P { x: Int } \
             fn make(x: Int) -> P { P { x: x } } \
             fn twice(p: P) -> P { P { x: p.x + p.x } } \
             fn main() -> Int { twice(make(4)).x }",
        );
        // Recursive function with an aggregate argument and return.
        assert_agree(
            "struct Acc { total: Int } \
             fn add(acc: Acc, n: Int) -> Acc { \
                 if n == 0 { acc } else { add(Acc { total: acc.total + n }, n - 1) } } \
             fn main() -> Int { add(Acc { total: 0 }, 5).total }",
        );
    }

    #[test]
    fn text_operations_agree() {
        for source in [
            "fn main() -> Text { \"a\" + \"b\" + \"c\" }",
            "fn main() -> Bool { \"abc\" == \"abc\" && \"abc\" != \"abd\" }",
            "fn identity(t: Text) -> Text { t } fn main() -> Text { identity(\"x\") }",
            "fn take(t: &Text) -> Int { 1 } \
             fn main() -> Int { let a = \"x\"; take(&a) + take(&a) }",
            "fn main() -> Bool { let a = \"x\"; let b = \"y\"; (a + b) == \"xy\" }",
            "fn main() -> Text { let empty = \"\"; empty + \"z\" }",
        ] {
            assert_agree(source);
        }
    }

    #[test]
    fn aggregate_with_text_agrees() {
        assert_agree(
            "struct S { t: Text, n: Int } \
             fn main() -> Text { let s = S { t: \"x\", n: 2 }; s.t }",
        );
        assert_agree(
            "enum E { A(Text), B } \
             fn main() -> Text { match E::A(\"payload\") { E::A(t) => t, E::B => \"none\" } }",
        );
    }

    #[test]
    fn recursive_aggregate_is_rejected() {
        let output = compile_source("struct S { next: S } fn main(s: S) { }");
        match output.result {
            Ok(_) => panic!("an infinitely sized struct must be rejected"),
            Err(errors) => assert!(
                errors
                    .iter()
                    .any(|error| error.message.contains("recursive")),
                "{errors:?}"
            ),
        }
    }

    #[test]
    fn references_agree() {
        assert_agree("fn main() -> Int { let value = 10; let r = &value; r; 1 }");
        assert_agree(
            "fn ignore(r: &Int) -> Int { 1 } fn main() -> Int { let value = 10; ignore(&value) }",
        );
        assert_agree(
            "fn pass(r: &Int) -> &Int { r } \
             fn main() -> Int { let value = 10; let r = pass(&value); r; 2 }",
        );
        assert_agree(
            "struct P { x: Int, y: Int } \
             fn main() -> Int { let p = P { x: 1, y: 2 }; let r = &p.x; r; 3 }",
        );
        assert_agree(
            "struct P { x: Int } fn take(p: &P) -> Int { 4 } \
             fn main() -> Int { let p = P { x: 1 }; take(&p) }",
        );
        assert_agree("fn main() -> Int { let mut value = 1; let r = &mut value; r; 5 }");
        assert_agree(
            "fn two(a: &Int, b: &mut Int) -> Int { 6 } \
             fn main() -> Int { let mut x = 1; let y = 2; two(&y, &mut x) }",
        );
        assert_agree(
            "struct Holder { r: &Int } \
             fn main() -> Int { let value = 1; let holder = Holder { r: &value }; holder; 7 }",
        );
        assert_agree(
            "fn depth(r: &Int, n: Int) -> Int { \
                 if n == 0 { 0 } else { depth(r, n - 1) + 1 } } \
             fn main() -> Int { let value = 1; depth(&value, 5) }",
        );
        assert_agree(
            "struct Inner { v: Int } struct Outer { inner: Inner } \
             fn main() -> Int { let o = Outer { inner: Inner { v: 3 } }; let r = &o.inner.v; r; 9 }",
        );
        assert_agree(
            "fn hold<T>(r: &T) -> Int { 1 } \
             fn main() -> Int { let value = 1; hold(&value) }",
        );
        assert_agree("fn main() -> Int { let value = 1; let r = &value; let s = r; s; 10 }");
    }

    #[test]
    fn dereference_agrees() {
        assert_agree("fn main() -> Int { let value = 10; let r = &value; *r }");
        assert_agree("fn main() -> Int { let mut value = 10; let r = &mut value; *r }");
        assert_agree("fn main() -> Int { let mut value = 10; let r = &mut value; *r = 20; value }");
        assert_agree("fn main() -> Int { let value = 1; let r = &value; let rr = &r; **rr }");
        assert_agree(
            "struct P { x: Int } fn main() -> Int { let p = P { x: 7 }; let r = &p; (*r).x }",
        );
        assert_agree(
            "fn main() -> Int { let mut x = 1; let a = &mut x; let b = &mut *a; *b = 5; *a }",
        );
    }

    #[test]
    fn mutation_agrees() {
        assert_agree("fn main() -> Int { let mut x = 1; x = x + 2; x = x * 3; x }");
        assert_agree(
            "fn main() -> Int { \
                 let mut sum = 0; \
                 let mut i = 1; \
                 while i <= 5 { sum = sum + i; i = i + 1; }; \
                 sum }",
        );
        assert_agree(
            "struct P { x: Int, y: Int } \
             fn main() -> Int { let mut p = P { x: 1, y: 2 }; p.x = 10; p.y = 20; p.x + p.y }",
        );
        assert_agree(
            "struct Inner { v: Int } struct Outer { inner: Inner } \
             fn main() -> Int { \
                 let mut o = Outer { inner: Inner { v: 1 } }; \
                 o.inner.v = 42; \
                 o.inner.v }",
        );
        assert_agree(
            "struct Pair<T> { first: T, second: T } \
             fn main() -> Int { \
                 let mut p = Pair { first: 1, second: 2 }; \
                 p.second = 10; \
                 p.first + p.second }",
        );
        // Runtime errors in an assignment's right-hand side agree.
        assert_agree("fn main() -> Int { let mut x = 0; x = 1 / 0; x }");
    }
}
