//! Ahead-of-time object generation for standalone executables.
//!
//! This reuses the exact CLIF translation of the JIT backend
//! (`cranelift::translate_function`); only the module backend differs
//! (`ObjectModule` instead of `JITModule`). The produced object exports a C
//! `main` wrapper that calls the Quintry entry point, prints a non-`Unit`
//! return value exactly like `quintry run`, and returns 0.

use std::collections::HashMap;

use cranelift_codegen::Context;
use cranelift_codegen::ir::{AbiParam, InstBuilder, Signature, types};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};

use crate::mir::validate::ValidatedProgram;
use crate::mir::{FnId, MirType};

use super::CodegenError;
use super::cranelift::{abi_signature, declare_runtime_functions, translate_function};

/// A relocatable object file plus the CLIF text it was generated from.
pub struct AotOutput {
    pub object: Vec<u8>,
    pub clif: String,
}

/// Compiles the program into a relocatable object exporting `main`.
pub fn compile_object(program: ValidatedProgram<'_>) -> Result<AotOutput, Vec<CodegenError>> {
    let mir = program.program();

    let mut flags_builder = settings::builder();
    if let Err(error) = flags_builder.set("use_colocated_libcalls", "false") {
        return Err(vec![CodegenError::new(None, error.to_string())]);
    }
    // The final link is static-PIE on musl, so position-independent code is
    // required (the JIT uses non-PIC code, which is fine in memory).
    if let Err(error) = flags_builder.set("is_pic", "true") {
        return Err(vec![CodegenError::new(None, error.to_string())]);
    }
    let flags = settings::Flags::new(flags_builder);
    let isa = match cranelift_native::builder()
        .map_err(|error| CodegenError::new(None, format!("unsupported host: {error}")))
        .and_then(|builder| {
            builder
                .finish(flags)
                .map_err(|error| CodegenError::new(None, format!("cannot build host ISA: {error}")))
        }) {
        Ok(isa) => isa,
        Err(error) => return Err(vec![error]),
    };
    let pointer = isa.pointer_type();
    let call_conv = isa.default_call_conv();
    let frontend_config = isa.frontend_config();
    let builder = match ObjectBuilder::new(isa, "quintry_program", default_libcall_names()) {
        Ok(builder) => builder,
        Err(error) => {
            return Err(vec![CodegenError::new(
                None,
                format!("cannot create object backend: {error}"),
            )]);
        }
    };
    let mut module = ObjectModule::new(builder);

    let runtime = match declare_runtime_functions(&mut module, call_conv, pointer) {
        Ok(runtime) => runtime,
        Err(error) => return Err(vec![error]),
    };

    // Declare every Quintry function (same names and signatures as the JIT).
    let mut errors = Vec::new();
    let mut func_ids = Vec::new();
    let mut signatures = Vec::new();
    for (index, function) in mir.functions.iter().enumerate() {
        let params: Vec<MirType> = function
            .params
            .iter()
            .map(|param| function.locals[param.0 as usize].ty.clone())
            .collect();
        let name = format!("quintry_fn_{index}");
        match abi_signature(mir, call_conv, pointer, &params, &function.ret_ty) {
            Ok(signature) => match module.declare_function(&name, Linkage::Local, &signature) {
                Ok(id) => {
                    func_ids.push(Some(id));
                    signatures.push(Some(signature));
                }
                Err(error) => {
                    errors.push(
                        CodegenError::new(
                            Some(function.span),
                            format!("cannot declare `{name}`: {error}"),
                        )
                        .with_file(&function.file),
                    );
                    func_ids.push(None);
                    signatures.push(None);
                }
            },
            Err(mut error) => {
                if error.span.is_none() {
                    error.span = Some(function.span);
                }
                error.file = Some(function.file.clone());
                errors.push(error);
                func_ids.push(None);
                signatures.push(None);
            }
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    let mut clif = String::new();
    let mut text_data: HashMap<String, DataId> = HashMap::new();
    for index in 0..mir.functions.len() {
        let (Some(func_id), Some(signature)) = (func_ids[index], signatures[index].clone()) else {
            continue;
        };
        let mut ctx = Context::new();
        ctx.func.signature = signature;
        ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, func_id.as_u32());
        let mut builder_ctx = FunctionBuilderContext::new();
        let translation_errors = translate_function(
            &mut module,
            &mut ctx,
            &mut builder_ctx,
            mir,
            FnId(index as u32),
            &func_ids,
            &runtime,
            pointer,
            call_conv,
            &mut text_data,
        );
        if !translation_errors.is_empty() {
            errors.extend(translation_errors);
            continue;
        }
        clif.push_str(&format!("; fn {index}\n{}\n", ctx.func));
        if let Err(error) = module.define_function(func_id, &mut ctx) {
            errors.push(CodegenError::new(
                None,
                format!("cannot define function {index}: {error}"),
            ));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    // The C entry point the CRT calls. It invokes the Quintry entry and
    // reproduces `quintry run`'s output for a non-Unit return value.
    let Some(entry_fn) = mir.entry else {
        return Err(vec![CodegenError::new(
            None,
            "the program has no entry point",
        )]);
    };
    let entry_mir = &mir.functions[entry_fn.0 as usize];
    if !entry_mir.params.is_empty() {
        return Err(vec![
            CodegenError::new(
                Some(entry_mir.span),
                "the entry point `main` must take no arguments",
            )
            .with_file(&entry_mir.file),
        ]);
    }

    let mut signature = Signature::new(call_conv);
    signature.params.push(AbiParam::new(types::I32)); // argc
    signature.params.push(AbiParam::new(pointer)); // argv
    signature.params.push(AbiParam::new(pointer)); // envp
    signature.returns.push(AbiParam::new(types::I32));
    // A small Rust shim provides the real C `main`; this exported symbol is
    // what it calls (the name cannot collide with the shim's own `main`).
    let main_id = match module.declare_function("quintry_main", Linkage::Export, &signature) {
        Ok(id) => id,
        Err(error) => {
            return Err(vec![CodegenError::new(
                None,
                format!("cannot declare `quintry_main`: {error}"),
            )]);
        }
    };

    let mut ctx = Context::new();
    ctx.func.signature = signature;
    ctx.func.name = cranelift_codegen::ir::UserFuncName::user(0, main_id.as_u32());
    let mut builder_ctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut builder_ctx);
        let block = builder.create_block();
        builder.append_block_params_for_function_params(block);
        builder.switch_to_block(block);
        builder.seal_block(block);

        let entry_id = func_ids[entry_fn.0 as usize].expect("declared entry");
        let entry_ref = module.declare_func_in_func(entry_id, builder.func);
        let call = builder.ins().call(entry_ref, &[]);
        let results = builder.inst_results(call).to_vec();
        match &entry_mir.ret_ty {
            MirType::Unit | MirType::Never => {}
            MirType::Int => {
                let function = module.declare_func_in_func(runtime.print_int, builder.func);
                let newline = builder.ins().iconst(types::I64, 1);
                builder.ins().call(function, &[results[0], newline]);
            }
            MirType::Bool => {
                let wide = builder.ins().uextend(types::I64, results[0]);
                let function = module.declare_func_in_func(runtime.print_bool, builder.func);
                let newline = builder.ins().iconst(types::I64, 1);
                builder.ins().call(function, &[wide, newline]);
            }
            MirType::Text => {
                let function = module.declare_func_in_func(runtime.print_text, builder.func);
                let newline = builder.ins().iconst(types::I64, 1);
                builder.ins().call(function, &[results[0], newline]);
            }
            other => {
                let text = mir.type_text(other);
                return Err(vec![
                    CodegenError::new(
                        Some(entry_mir.span),
                        format!("the return type `{text}` of `main` is not supported by the AOT backend yet"),
                    )
                    .with_file(&entry_mir.file),
                ]);
            }
        }

        let zero = builder.ins().iconst(types::I32, 0);
        builder.ins().return_(&[zero]);
        builder.finalize(frontend_config);
    }
    clif.push_str(&format!("; main wrapper\n{}\n", ctx.func));
    if let Err(error) = module.define_function(main_id, &mut ctx) {
        return Err(vec![CodegenError::new(
            None,
            format!("cannot define `quintry_main`: {error}"),
        )]);
    }

    let product = module.finish();
    let object = product.emit().map_err(|error| {
        vec![CodegenError::new(
            None,
            format!("cannot emit object: {error}"),
        )]
    })?;
    Ok(AotOutput { object, clif })
}
