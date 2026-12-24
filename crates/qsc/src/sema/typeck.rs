//! Type checking and HIR construction.
//!
//! The checker runs in two passes so that items can refer to each other
//! regardless of declaration order:
//!
//! 1. **Signatures:** resolve types of items, struct fields, enum variants,
//!    type aliases. The result is cached per [`DefId`].
//! 2. **Bodies:** check function bodies and const initializers, building the
//!    typed HIR.
//!
//! # Initial type rules
//!
//! - Primitive types: `Int` (i64), `Bool`, `Text`, `Unit`, `Never`.
//! - `()` is `Unit`; `(T)` is a one-element tuple; `(T, U)` is a tuple.
//! - `Never` is the bottom type: a diverging expression may be used where any
//!   other type is expected.
//! - `&T` / `&mut T` are reference types. M3 checks their types only; borrow
//!   checking is a later milestone.
//! - Arithmetic (`+ - * / %`) and ordering (`< <= > >=`) require `Int`.
//! - `==` / `!=` require both sides to have the same `Int` or `Bool` type.
//! - `&&` / `||` require `Bool`.
//! - `if`/`while` conditions must be `Bool`; both branches of `if` must agree.
//! - `while` bodies must be `Unit`.
//! - Calls require a function type; argument count and types must match.
//! - `let` without an annotation takes the initializer's type.
//! - Struct literals require every field exactly once.
//! - Only `let mut` bindings (and fields of them) may be assigned; parameters
//!   are immutable and shadowing creates an independent binding.
//!
//! Types that are already invalid (`Type::Error`) propagate silently to avoid
//! cascading diagnostics.

use std::collections::HashMap;

use crate::ast::{self, BinaryOp, ExprKind, Item, UnaryOp};
use crate::diag::{Diag, LineIndex, Span};
use crate::hir::{
    DefId, DefInfo, DefKind, HirAssign, HirBlock, HirConst, HirEnum, HirExpr, HirExprKind,
    HirField, HirFieldInit, HirFn, HirItem, HirLet, HirMatchArm, HirModule, HirParam, HirPattern,
    HirPatternKind, HirPlace, HirPrint, HirProgram, HirProjection, HirStmt, HirStruct, HirTheorem,
    HirTypeAlias, HirVariant, LocalId, LocalInfo, ModuleId, ParamId, ParamRef, Type,
};

use super::SemaDiagnostic;
use super::contracts::{self, ContractObligation};
use super::elaborate::TheoremCheck;
use super::exhaustiveness::{CtorInfo, Pat, is_useful};
use super::infer;
use super::resolve::{PathMode, PathTarget, Resolution};

pub struct CheckOutput {
    pub hir: HirProgram,
    pub diagnostics: Vec<SemaDiagnostic>,
    /// Per-theorem elaboration and verification results (consumed by QRE).
    pub theorems: Vec<TheoremCheck>,
    /// Contract verification obligations (consumed by QRE).
    pub contracts: Vec<ContractObligation>,
}

pub fn check(resolution: &Resolution, diagnostics: Vec<SemaDiagnostic>) -> CheckOutput {
    let def_count = resolution.defs.len();
    let mut checker = Checker {
        resolution,
        diagnostics,
        def_types: vec![Type::Error; def_count],
        struct_fields: vec![None; def_count],
        alias_targets: vec![None; def_count],
        alias_in_progress: vec![false; def_count],
        enum_arities: HashMap::new(),
        type_params: HashMap::new(),
        module: ModuleId(0),
        items: resolution
            .modules
            .iter()
            .map(|module| vec![None; module.program.items.len()])
            .collect(),
        theorems: Vec::new(),
        contracts: Vec::new(),
    };
    checker.check_signatures();
    checker.check_bodies();
    checker.check_call_sites();
    checker.finish()
}

struct Checker<'a> {
    resolution: &'a Resolution,
    diagnostics: Vec<SemaDiagnostic>,
    /// Resolved type of each definition (function signature, const type,
    /// variant constructor type, ...).
    def_types: Vec<Type>,
    /// For structs: fields in declaration order.
    struct_fields: Vec<Option<Vec<HirField>>>,
    alias_targets: Vec<Option<Type>>,
    alias_in_progress: Vec<bool>,
    /// Enum definition → arity of each variant (for pattern exhaustiveness).
    enum_arities: HashMap<DefId, Vec<usize>>,
    /// Generic parameters of the declaration being resolved. M3 does not
    /// support generics, so they map to `Type::Error` after one diagnostic.
    type_params: HashMap<String, Type>,
    module: ModuleId,
    /// Lowered items, indexed by module and AST item index.
    items: Vec<Vec<Option<HirItem>>>,
    /// Theorem elaboration results, in declaration order.
    theorems: Vec<TheoremCheck>,
    /// Contract verification obligations, in declaration order.
    contracts: Vec<ContractObligation>,
}

impl Checker<'_> {
    // -- diagnostics --------------------------------------------------------

    fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics.push(SemaDiagnostic {
            module: self.module,
            diag: Diag::error(code, span, message),
        });
    }

    fn error_with_note(
        &mut self,
        code: &'static str,
        span: Span,
        message: impl Into<String>,
        note: impl Into<String>,
    ) {
        self.diagnostics.push(SemaDiagnostic {
            module: self.module,
            diag: Diag::error(code, span, message).with_note(note),
        });
    }

    fn warning(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics.push(SemaDiagnostic {
            module: self.module,
            diag: Diag::warning(code, span, message),
        });
    }

    fn warning_with_note(
        &mut self,
        code: &'static str,
        span: Span,
        message: impl Into<String>,
        note: impl Into<String>,
    ) {
        self.diagnostics.push(SemaDiagnostic {
            module: self.module,
            diag: Diag::warning(code, span, message).with_note(note),
        });
    }

    fn location(&self, module: ModuleId, span: Span) -> String {
        let source = self.resolution.source(module);
        let index = LineIndex::new(source);
        index.render_span(source, span)
    }

    fn item_def(&self, item_index: usize) -> DefId {
        self.resolution.modules[self.module.0 as usize].item_defs[item_index]
            .expect("declaration items always have a DefId")
    }

    // -- generic parameter scoping ---------------------------------------------

    fn begin_type_params(&mut self, def: DefId, generics: &[ast::Ident]) -> HashMap<String, Type> {
        let saved = std::mem::take(&mut self.type_params);
        if !generics.is_empty() {
            let ids = self.resolution.def(def).generic_params.clone();
            for (generic, id) in generics.iter().zip(ids) {
                self.type_params.insert(
                    generic.name.clone(),
                    Type::Param(ParamRef {
                        id,
                        name: generic.name.clone(),
                    }),
                );
            }
        }
        saved
    }

    fn end_type_params(&mut self, saved: HashMap<String, Type>) {
        self.type_params = saved;
    }

    // -- pass 1: signatures ---------------------------------------------------

    fn check_signatures(&mut self) {
        for module_index in 0..self.resolution.modules.len() {
            let module_id = ModuleId(module_index as u32);
            self.module = module_id;
            let item_count = self.resolution.modules[module_index].program.items.len();
            for item_index in 0..item_count {
                let item = self.resolution.modules[module_index].program.items[item_index].clone();
                let def = self.resolution.modules[module_index].item_defs[item_index];
                match &item {
                    Item::Fn(decl) => self.signature_fn(def.expect("fn declaration"), decl),
                    Item::Const(decl) => {
                        self.signature_const(def.expect("const declaration"), decl)
                    }
                    Item::Struct(decl) => {
                        self.signature_struct(def.expect("struct declaration"), decl, item_index)
                    }
                    Item::Enum(decl) => {
                        self.signature_enum(def.expect("enum declaration"), decl, item_index)
                    }
                    Item::TypeAlias(decl) => {
                        self.signature_type_alias(def.expect("type alias"), decl, item_index)
                    }
                    Item::Theorem(_) => {
                        self.signature_theorem(def.expect("theorem declaration"), item_index)
                    }
                    Item::Mod(_) | Item::Use(_) => {}
                }
            }
        }
    }

    fn signature_fn(&mut self, def: DefId, decl: &ast::FnDecl) {
        let saved = self.begin_type_params(def, &decl.generics);
        let mut params = Vec::new();
        for param in &decl.params {
            params.push(self.resolve_type(&param.ty));
        }
        let ret = decl
            .ret
            .as_ref()
            .map(|ty| self.resolve_type(ty))
            .unwrap_or(Type::Unit);
        self.end_type_params(saved);
        self.def_types[def.0 as usize] = Type::fn_type(params, ret);
    }

    fn signature_const(&mut self, def: DefId, decl: &ast::ConstDecl) {
        let ty = self.resolve_type(&decl.ty);
        self.def_types[def.0 as usize] = ty;
    }

    fn signature_struct(&mut self, def: DefId, decl: &ast::StructDecl, item_index: usize) {
        let saved = self.begin_type_params(def, &decl.generics);
        let mut fields: Vec<HirField> = Vec::new();
        let mut seen: HashMap<String, Span> = HashMap::new();
        for (index, field) in decl.fields.iter().enumerate() {
            let ty = self.resolve_type(&field.ty);
            if let Some(previous) = seen.insert(field.name.name.clone(), field.name.span) {
                let location = self.location(self.module, previous);
                self.error_with_note(
                    "E0302",
                    field.name.span,
                    format!("field `{}` is declared multiple times", field.name.name),
                    format!("previous declaration at {location}"),
                );
            }
            fields.push(HirField {
                index: index as u32,
                name: field.name.name.clone(),
                ty,
                span: field.span,
            });
        }
        self.end_type_params(saved);
        self.def_types[def.0 as usize] = Type::adt(def);
        self.struct_fields[def.0 as usize] = Some(fields.clone());
        self.items[self.module.0 as usize][item_index] = Some(HirItem::Struct(HirStruct {
            def,
            name: decl.name.name.clone(),
            fields,
            span: decl.span,
        }));
    }

    fn signature_enum(&mut self, def: DefId, decl: &ast::EnumDecl, item_index: usize) {
        let saved = self.begin_type_params(def, &decl.generics);
        let variant_defs = self.resolution.def(def).variant_defs.clone();
        // The enum's own parameters, as they appear in variant constructor
        // types: `Some(T)` is `fn(T) -> Option<T>`.
        let param_types: Vec<Type> = decl
            .generics
            .iter()
            .zip(self.resolution.def(def).generic_params.iter().copied())
            .map(|(generic, id)| {
                Type::Param(ParamRef {
                    id,
                    name: generic.name.clone(),
                })
            })
            .collect();
        let enum_type = Type::Adt {
            def,
            args: param_types,
        };
        let mut variants: Vec<HirVariant> = Vec::new();
        let mut seen: HashMap<String, Span> = HashMap::new();
        for (index, variant) in decl.variants.iter().enumerate() {
            let variant_def = variant_defs[index];
            if let Some(previous) = seen.insert(variant.name.name.clone(), variant.name.span) {
                let location = self.location(self.module, previous);
                self.error_with_note(
                    "E0302",
                    variant.name.span,
                    format!("variant `{}` is declared multiple times", variant.name.name),
                    format!("previous declaration at {location}"),
                );
            }
            let mut fields = Vec::new();
            for field in &variant.fields {
                fields.push(self.resolve_type(field));
            }
            self.def_types[variant_def.0 as usize] = if fields.is_empty() {
                enum_type.clone()
            } else {
                Type::fn_type(fields.clone(), enum_type.clone())
            };
            variants.push(HirVariant {
                def: variant_def,
                name: variant.name.name.clone(),
                fields,
                span: variant.span,
            });
        }
        self.end_type_params(saved);
        self.enum_arities.insert(
            def,
            decl.variants
                .iter()
                .map(|variant| variant.fields.len())
                .collect(),
        );
        self.items[self.module.0 as usize][item_index] = Some(HirItem::Enum(HirEnum {
            def,
            name: decl.name.name.clone(),
            variants,
            span: decl.span,
        }));
    }

    fn signature_type_alias(&mut self, def: DefId, decl: &ast::TypeAliasDecl, item_index: usize) {
        // Resolve the declaration's own target with its parameters as
        // arguments: the cached target keeps its parameters.
        let own_args: Vec<Type> = self
            .resolution
            .def(def)
            .generic_params
            .iter()
            .enumerate()
            .map(|(index, id)| {
                Type::Param(ParamRef {
                    id: *id,
                    name: decl
                        .generics
                        .get(index)
                        .map(|generic| generic.name.clone())
                        .unwrap_or_default(),
                })
            })
            .collect();
        let target = self.resolve_alias(def, decl.name.span, own_args);
        self.items[self.module.0 as usize][item_index] = Some(HirItem::TypeAlias(HirTypeAlias {
            def,
            name: decl.name.name.clone(),
            target,
            span: decl.span,
        }));
    }

    fn signature_theorem(&mut self, def: DefId, item_index: usize) {
        let span = self.resolution.def(def).span;
        let name = self.resolution.def(def).name.clone();
        let declaration = self.resolution.modules[self.module.0 as usize]
            .program
            .items[item_index]
            .clone();
        let status = match declaration {
            Item::Theorem(decl) => {
                let check = crate::sema::elaborate::check_theorem(&decl, self.module);
                let had_errors = check
                    .diagnostics
                    .iter()
                    .any(|diag| diag.severity == crate::diag::Severity::Error);
                for diag in check.diagnostics.clone() {
                    self.diagnostics.push(SemaDiagnostic {
                        module: self.module,
                        diag,
                    });
                }
                if check.status == qpt::VerificationStatus::Unproven && !had_errors {
                    self.warning("W0301", span, "theorem is UNPROVEN: no proof was supplied");
                }
                let status = check.status;
                self.theorems.push(check);
                status
            }
            _ => qpt::VerificationStatus::Unproven,
        };
        self.items[self.module.0 as usize][item_index] = Some(HirItem::Theorem(HirTheorem {
            def,
            name,
            status,
            span,
        }));
    }

    // -- type resolution -------------------------------------------------------

    fn resolve_alias(&mut self, def: DefId, use_span: Span, args: Vec<Type>) -> Type {
        let target = if let Some(target) = &self.alias_targets[def.0 as usize] {
            target.clone()
        } else {
            if self.alias_in_progress[def.0 as usize] {
                let name = self.resolution.def(def).name.clone();
                self.error(
                    "E0303",
                    use_span,
                    format!("cyclic type alias involving `{name}`"),
                );
                return Type::Error;
            }

            let data = self.resolution.def(def).clone();
            let item = self.resolution.modules[data.module.0 as usize]
                .program
                .items[data.item_index]
                .clone();
            let Item::TypeAlias(decl) = item else {
                return Type::Error;
            };

            self.alias_in_progress[def.0 as usize] = true;
            let saved_module = self.module;
            self.module = data.module;
            let saved = self.begin_type_params(def, &decl.generics);
            let target = self.resolve_type(&decl.ty);
            self.end_type_params(saved);
            self.module = saved_module;
            self.alias_in_progress[def.0 as usize] = false;

            self.alias_targets[def.0 as usize] = Some(target.clone());
            target
        };

        // Generic aliases are expanded per use; the cached target keeps its
        // parameters.
        let params = self.resolution.def(def).generic_params.clone();
        let subst: HashMap<ParamId, Type> = params.into_iter().zip(args).collect();
        target.substitute(&subst)
    }

    /// Resolves a named type (struct, enum or alias) with its type arguments.
    fn resolve_named_type(&mut self, def: DefId, args: &[ast::TypeExpr], span: Span) -> Type {
        let params = self.resolution.def(def).generic_params.clone();
        let name = self.resolution.def(def).name.clone();
        let kind = self.resolution.def(def).kind;
        if args.len() != params.len() {
            self.error(
                "E0702",
                span,
                format!(
                    "`{name}` expects {} type argument(s), found {}",
                    params.len(),
                    args.len()
                ),
            );
        }
        let mut resolved: Vec<Type> = args.iter().map(|arg| self.resolve_type(arg)).collect();
        resolved.resize(params.len(), Type::Error);
        resolved.truncate(params.len());
        match kind {
            DefKind::Struct | DefKind::Enum => Type::Adt {
                def,
                args: resolved,
            },
            DefKind::TypeAlias => self.resolve_alias(def, span, resolved),
            _ => {
                self.error("E0305", span, "expected a type");
                Type::Error
            }
        }
    }

    fn resolve_type(&mut self, ty: &ast::TypeExpr) -> Type {
        match &ty.kind {
            ast::TypeExprKind::Path { name, generics } => {
                if let Some(param) = self.type_params.get(&name.name).cloned() {
                    if !generics.is_empty() {
                        self.error(
                            "E0703",
                            ty.span,
                            format!("type parameter `{}` cannot take type arguments", name.name),
                        );
                    }
                    return param.clone();
                }
                match name.name.as_str() {
                    "Int" | "Bool" | "Unit" | "Never" | "Text" => {
                        if !generics.is_empty() {
                            self.error(
                                "E0703",
                                ty.span,
                                format!("`{}` takes no type arguments", name.name),
                            );
                        }
                        match name.name.as_str() {
                            "Int" => Type::Int,
                            "Bool" => Type::Bool,
                            "Unit" => Type::Unit,
                            "Never" => Type::Never,
                            _ => Type::Text,
                        }
                    }
                    _ => {
                        let path = ast::Path {
                            segments: vec![name.clone()],
                            generic_args: Vec::new(),
                            span: ty.span,
                        };
                        match self
                            .resolution
                            .resolve_path(self.module, &path, PathMode::Type)
                        {
                            Ok(PathTarget::Def(def)) => {
                                self.resolve_named_type(def, generics, ty.span)
                            }
                            Ok(PathTarget::Module(_)) => {
                                self.error("E0305", ty.span, "expected a type, found a module");
                                Type::Error
                            }
                            Err(error) => {
                                self.error("E0301", error.span, error.message);
                                Type::Error
                            }
                        }
                    }
                }
            }
            ast::TypeExprKind::Tuple(elems) => {
                if elems.is_empty() {
                    Type::Unit
                } else {
                    Type::Tuple(elems.iter().map(|elem| self.resolve_type(elem)).collect())
                }
            }
            ast::TypeExprKind::Ref { mutable, inner } => Type::Ref {
                mutable: *mutable,
                inner: Box::new(self.resolve_type(inner)),
            },
            ast::TypeExprKind::Fn { params, ret } => {
                let params = params
                    .iter()
                    .map(|param| self.resolve_type(param))
                    .collect();
                let ret = ret
                    .as_ref()
                    .map(|ret| self.resolve_type(ret))
                    .unwrap_or(Type::Unit);
                Type::fn_type(params, ret)
            }
            ast::TypeExprKind::Error => Type::Error,
        }
    }

    // -- pass 2: bodies ---------------------------------------------------------

    fn check_bodies(&mut self) {
        for module_index in 0..self.resolution.modules.len() {
            let module_id = ModuleId(module_index as u32);
            self.module = module_id;
            let item_count = self.resolution.modules[module_index].program.items.len();
            for item_index in 0..item_count {
                let item = self.resolution.modules[module_index].program.items[item_index].clone();
                match &item {
                    Item::Fn(decl) => {
                        let def = self.item_def(item_index);
                        let hir = self.check_fn(def, decl);
                        self.items[module_index][item_index] = Some(HirItem::Fn(hir));
                    }
                    Item::Const(decl) => {
                        let def = self.item_def(item_index);
                        let hir = self.check_const(def, decl);
                        self.items[module_index][item_index] = Some(HirItem::Const(hir));
                    }
                    _ => {}
                }
            }
        }
    }

    fn check_fn(&mut self, def: DefId, decl: &ast::FnDecl) -> HirFn {
        let fn_type = self.def_types[def.0 as usize].clone();
        let (param_types, ret) = match fn_type {
            Type::Fn { params, ret } => (params, *ret),
            _ => (Vec::new(), Type::Unit),
        };
        let generics: Vec<(ParamId, String)> = decl
            .generics
            .iter()
            .zip(self.resolution.def(def).generic_params.iter().copied())
            .map(|(generic, id)| (id, generic.name.clone()))
            .collect();
        let mut ctx = FnCtx::new(ret.clone(), generics);

        for (param, ty) in decl.params.iter().zip(param_types) {
            let local = ctx.push_local(LocalInfo {
                name: param.name.name.clone(),
                ty: ty.clone(),
                mutable: false,
                span: param.name.span,
            });
            if let Some(previous) = ctx.insert(param.name.name.clone(), local) {
                let previous_span = ctx.local(previous).span;
                let location = self.location(self.module, previous_span);
                self.error_with_note(
                    "E0302",
                    param.name.span,
                    format!("parameter `{}` is declared multiple times", param.name.name),
                    format!("previous declaration at {location}"),
                );
            }
            ctx.params.push(HirParam {
                local,
                name: param.name.name.clone(),
                ty,
                span: param.span,
            });
        }

        let mut requires = Vec::new();
        for expr in &decl.requires {
            let hir = self.check_expr(&mut ctx, expr);
            self.expect_type(&Type::Bool, &hir, "a `requires` clause must be `Bool`");
            self.check_contract_purity(&hir);
            self.check_contract_shape(&hir);
            requires.push(hir);
        }

        let mut ensures = Vec::new();
        for expr in &decl.ensures {
            ctx.push_scope();
            let result_local = ctx.push_local(LocalInfo {
                name: "result".to_string(),
                ty: ret.clone(),
                mutable: false,
                span: expr.span,
            });
            // `result` shadows a parameter of the same name inside `ensures`.
            let _ = ctx.insert("result".to_string(), result_local);
            let hir = self.check_expr(&mut ctx, expr);
            self.expect_type(&Type::Bool, &hir, "an `ensures` clause must be `Bool`");
            self.check_contract_purity(&hir);
            self.check_contract_shape(&hir);
            ctx.pop_scope();
            ensures.push(hir);
        }

        let body = self.check_block(&mut ctx, &decl.body);
        self.coerce(&ret, &body.ty, decl.body.span, "the function body");

        let hir_fn = HirFn {
            def,
            name: decl.name.name.clone(),
            params: ctx.params,
            ret,
            requires,
            ensures,
            body,
            locals: ctx.locals,
            span: decl.span,
        };

        // Contract obligations: QPT decides, QRE explains, never the reverse.
        let obligations = contracts::check_function(&hir_fn, self.module, &self.resolution.defs);
        for obligation in &obligations {
            match obligation.status {
                qpt::VerificationStatus::Verified => {}
                qpt::VerificationStatus::Invalid => {
                    // INVALID is only assigned when QPT accepted a refutation.
                    let message = if obligation.refuted {
                        "contract cannot hold: QPT proved the negation of `ensures` from the preconditions"
                            .to_string()
                    } else {
                        "contract obligation is invalid without refutation evidence".to_string()
                    };
                    self.error("E1007", obligation.span, message);
                }
                qpt::VerificationStatus::Unproven => {
                    // A rejected candidate proof is not a counterexample.
                    match &obligation.kernel_error {
                        Some(error) => self.warning_with_note(
                            "W0302",
                            obligation.span,
                            "contract obligation could not be proven",
                            format!(
                                "QPT rejected the last candidate proof; this is not evidence of invalidity: {error}"
                            ),
                        ),
                        None => self.warning(
                            "W0302",
                            obligation.span,
                            "contract obligation could not be proven",
                        ),
                    }
                }
            }
        }
        self.contracts.extend(obligations);
        hir_fn
    }

    /// Contracts are assertion expressions, not statements.
    fn check_contract_shape(&mut self, expr: &HirExpr) {
        if let Some(span) = contracts::unsupported_contract_form(expr) {
            self.error(
                "E1010",
                span,
                "this form is not supported in a contract expression; use a pure Boolean expression",
            );
        }
    }

    /// Verifies preconditions at every call to a contracted function.
    fn check_call_sites(&mut self) {
        let functions: Vec<(ModuleId, HirFn)> = self
            .items
            .iter()
            .enumerate()
            .flat_map(|(module, items)| {
                items.iter().flatten().filter_map(move |item| match item {
                    HirItem::Fn(function) => Some((ModuleId(module as u32), function.clone())),
                    _ => None,
                })
            })
            .collect();
        if functions.is_empty() {
            return;
        }
        let obligations = contracts::check_call_sites(&functions, self.resolution);
        for obligation in &obligations {
            let callee = obligation
                .call_site
                .as_ref()
                .map(|call| call.callee.as_str())
                .unwrap_or("?");
            match obligation.status {
                qpt::VerificationStatus::Verified => {}
                qpt::VerificationStatus::Invalid => {
                    let declaration = obligation
                        .call_site
                        .as_ref()
                        .map(|call| call.contract_location.clone())
                        .unwrap_or_default();
                    self.error_with_note(
                        "E1009",
                        obligation.span,
                        format!("call to `{callee}` does not satisfy its precondition"),
                        format!("the precondition is declared at {declaration}"),
                    );
                }
                qpt::VerificationStatus::Unproven => {
                    self.warning_with_note(
                        "W0303",
                        obligation.span,
                        format!("precondition of `{callee}` could not be verified at this call"),
                        format!("required: `{}`", obligation.expression),
                    );
                }
            }
        }
        self.contracts.extend(obligations);
    }

    /// Contracts are assertions: they may read state but not mutate it.
    fn check_contract_purity(&mut self, expr: &HirExpr) {
        if contracts::contains_mutation(expr) {
            self.error(
                "E1008",
                expr.span,
                "contract expressions must not mutate state (`&mut` or assignment)",
            );
        }
    }

    fn check_const(&mut self, def: DefId, decl: &ast::ConstDecl) -> HirConst {
        let expected = self.def_types[def.0 as usize].clone();
        let mut ctx = FnCtx::new(Type::Unit, Vec::new());
        let value = self.check_expr(&mut ctx, &decl.value);
        self.coerce(
            &expected,
            &value.ty,
            decl.value.span,
            "the const initializer",
        );
        HirConst {
            def,
            name: decl.name.name.clone(),
            ty: expected,
            value,
            span: decl.span,
        }
    }

    // -- blocks and statements ----------------------------------------------------

    fn check_block(&mut self, ctx: &mut FnCtx, block: &ast::Block) -> HirBlock {
        ctx.push_scope();
        let mut stmts = Vec::new();
        for stmt in &block.statements {
            match stmt {
                ast::Stmt::Let(let_stmt) => stmts.push(HirStmt::Let(self.check_let(ctx, let_stmt))),
                ast::Stmt::Assign(assign) => {
                    if let Some(assign) = self.check_assign(ctx, assign) {
                        stmts.push(HirStmt::Assign(assign));
                    }
                }
                ast::Stmt::Print(print) => {
                    let value = self.check_expr(ctx, &print.value);
                    if !matches!(value.ty, Type::Int | Type::Bool | Type::Text | Type::Error) {
                        self.error(
                            "E0304",
                            print.value.span,
                            format!(
                                "`print` supports `Int`, `Bool` and `Text`, found `{}`",
                                value.ty
                            ),
                        );
                    }
                    stmts.push(HirStmt::Print(HirPrint {
                        value,
                        newline: print.newline,
                        span: print.span,
                    }));
                }
                ast::Stmt::Expr(expr) => stmts.push(HirStmt::Expr(self.check_expr(ctx, expr))),
            }
        }
        let tail = block
            .tail
            .as_ref()
            .map(|expr| Box::new(self.check_expr(ctx, expr)));
        let ty = tail.as_ref().map_or(Type::Unit, |expr| expr.ty.clone());
        ctx.pop_scope();
        HirBlock {
            stmts,
            tail,
            ty,
            span: block.span,
        }
    }

    fn check_let(&mut self, ctx: &mut FnCtx, stmt: &ast::LetStmt) -> HirLet {
        let init = self.check_expr(ctx, &stmt.init);
        let ty = if let Some(annotation) = &stmt.ty {
            let annotated = self.resolve_type(annotation);
            self.coerce(&annotated, &init.ty, stmt.init.span, "the initializer");
            annotated
        } else {
            init.ty.clone()
        };
        let local = ctx.push_local(LocalInfo {
            name: stmt.name.name.clone(),
            ty: ty.clone(),
            mutable: stmt.mutable,
            span: stmt.name.span,
        });
        // Same-scope rebinding shadows the previous binding (documented rule).
        let _ = ctx.insert(stmt.name.name.clone(), local);
        HirLet {
            local,
            name: stmt.name.name.clone(),
            mutable: stmt.mutable,
            ty,
            init,
            span: stmt.span,
        }
    }

    /// Checks `place = value;`: resolves the destination place, enforces root
    /// mutability, checks the value exactly once and returns a typed
    /// assignment. Returns `None` when the place could not be resolved.
    fn check_assign(&mut self, ctx: &mut FnCtx, stmt: &ast::AssignStmt) -> Option<HirAssign> {
        let place = self.resolve_place(ctx, &stmt.target);
        // Check the right-hand side even if the place is invalid, so the
        // user gets all independent errors at once.
        let value = self.check_expr(ctx, &stmt.value);
        let place = place?;

        let has_deref = place
            .projection
            .iter()
            .any(|projection| matches!(projection, HirProjection::Deref { .. }));
        if has_deref {
            // Writing through a reference requires `&mut` at every level;
            // the binding itself need not be `mut`.
            if place
                .projection
                .iter()
                .any(|projection| matches!(projection, HirProjection::Deref { mutable: false }))
            {
                self.error(
                    "E0917",
                    stmt.target.span,
                    "cannot write through a shared reference",
                );
            }
        } else if !ctx.local(place.local).mutable {
            let binding = ctx.local(place.local);
            let name = binding.name.clone();
            let location = self.location(self.module, binding.span);
            self.error_with_note(
                "E0801",
                stmt.target.span,
                format!("cannot assign to immutable binding `{name}`"),
                format!("the binding at {location} is not declared `mut`"),
            );
        }
        self.coerce(&place.ty, &value.ty, stmt.value.span, "the assigned value");
        Some(HirAssign {
            place,
            value,
            span: stmt.span,
        })
    }

    /// Resolves an assignment target into a place (local + field projections).
    fn resolve_place(&mut self, ctx: &FnCtx, target: &ast::Expr) -> Option<HirPlace> {
        match &target.kind {
            ExprKind::Path(path) if path.segments.len() == 1 && path.generic_args.is_empty() => {
                match ctx.lookup(&path.segments[0].name) {
                    Some(local) => Some(HirPlace {
                        local,
                        projection: Vec::new(),
                        ty: ctx.local(local).ty.clone(),
                        span: target.span,
                    }),
                    None => {
                        self.error(
                            "E0301",
                            target.span,
                            format!("cannot find `{}` in this scope", path.segments[0].name),
                        );
                        None
                    }
                }
            }
            ExprKind::Field { base, field } => {
                let base = self.resolve_place(ctx, base)?;
                match &base.ty {
                    Type::Adt { def, args } => {
                        let subst: HashMap<ParamId, Type> = self
                            .resolution
                            .def(*def)
                            .generic_params
                            .iter()
                            .copied()
                            .zip(args.iter().cloned())
                            .collect();
                        let fields = self.struct_fields[def.0 as usize].clone();
                        match fields {
                            Some(fields) => match fields.iter().find(|f| f.name == field.name) {
                                Some(found) => {
                                    let mut projection = base.projection;
                                    projection.push(HirProjection::Field(found.index));
                                    Some(HirPlace {
                                        local: base.local,
                                        projection,
                                        ty: found.ty.substitute(&subst),
                                        span: target.span,
                                    })
                                }
                                None => {
                                    self.error(
                                        "E0309",
                                        field.span,
                                        format!(
                                            "type `{}` has no field `{}`",
                                            self.resolution.def(*def).name,
                                            field.name
                                        ),
                                    );
                                    None
                                }
                            },
                            None => {
                                self.error(
                                    "E0309",
                                    field.span,
                                    format!(
                                        "type `{}` has no fields",
                                        self.resolution.def(*def).name
                                    ),
                                );
                                None
                            }
                        }
                    }
                    Type::Error => None,
                    other => {
                        self.error("E0309", field.span, format!("type `{other}` has no fields"));
                        None
                    }
                }
            }
            ExprKind::Unary {
                op: UnaryOp::Deref,
                operand,
            } => {
                let base = self.resolve_place(ctx, operand)?;
                match &base.ty {
                    Type::Ref { mutable, inner } => {
                        let mut projection = base.projection;
                        projection.push(HirProjection::Deref { mutable: *mutable });
                        Some(HirPlace {
                            local: base.local,
                            projection,
                            ty: (**inner).clone(),
                            span: target.span,
                        })
                    }
                    Type::Error => None,
                    other => {
                        self.error(
                            "E0307",
                            target.span,
                            format!("cannot dereference `{other}`: not a reference"),
                        );
                        None
                    }
                }
            }
            _ => {
                self.error(
                    "E0802",
                    target.span,
                    "invalid assignment target: expected a local variable or a field of one",
                );
                None
            }
        }
    }

    // -- expressions ----------------------------------------------------------------

    fn expr(&self, kind: HirExprKind, ty: Type, span: Span) -> HirExpr {
        HirExpr { kind, ty, span }
    }

    fn error_expr(&self, span: Span) -> HirExpr {
        self.expr(HirExprKind::Error, Type::Error, span)
    }

    fn check_expr(&mut self, ctx: &mut FnCtx, expr: &ast::Expr) -> HirExpr {
        let span = expr.span;
        match &expr.kind {
            ExprKind::Int { value } => self.expr(HirExprKind::Int(*value), Type::Int, span),
            ExprKind::Str { value } => self.expr(HirExprKind::Str(value.clone()), Type::Text, span),
            ExprKind::Input => self.expr(HirExprKind::Input, Type::Text, span),
            ExprKind::ToText(inner) => {
                let inner = self.check_expr(ctx, inner);
                if !matches!(inner.ty, Type::Int | Type::Bool | Type::Text | Type::Error) {
                    self.error(
                        "E0304",
                        inner.span,
                        format!(
                            "`to_string` supports `Int`, `Bool` and `Text`, found `{}`",
                            inner.ty
                        ),
                    );
                }
                self.expr(HirExprKind::ToText(Box::new(inner)), Type::Text, span)
            }
            ExprKind::Bool { value } => self.expr(HirExprKind::Bool(*value), Type::Bool, span),
            ExprKind::Path(path) => self.check_path(ctx, path, span),
            ExprKind::Tuple(elems) => {
                let elems: Vec<HirExpr> = elems
                    .iter()
                    .map(|elem| self.check_expr(ctx, elem))
                    .collect();
                let ty = if elems.is_empty() {
                    Type::Unit
                } else {
                    Type::Tuple(elems.iter().map(|elem| elem.ty.clone()).collect())
                };
                self.expr(HirExprKind::Tuple(elems), ty, span)
            }
            ExprKind::Struct { path, fields } => self.check_struct_expr(ctx, path, fields, span),
            ExprKind::Field { base, field } => {
                let base = self.check_expr(ctx, base);
                let (index, name, ty) = match &base.ty {
                    Type::Adt { def, args } => {
                        let subst: HashMap<ParamId, Type> = self
                            .resolution
                            .def(*def)
                            .generic_params
                            .iter()
                            .copied()
                            .zip(args.iter().cloned())
                            .collect();
                        let fields = self.struct_fields[def.0 as usize].clone();
                        match fields {
                            Some(fields) => match fields.iter().find(|f| f.name == field.name) {
                                Some(found) => {
                                    (found.index, found.name.clone(), found.ty.substitute(&subst))
                                }
                                None => {
                                    self.error(
                                        "E0309",
                                        field.span,
                                        format!(
                                            "type `{}` has no field `{}`",
                                            self.resolution.def(*def).name,
                                            field.name
                                        ),
                                    );
                                    (u32::MAX, field.name.clone(), Type::Error)
                                }
                            },
                            None => {
                                self.error(
                                    "E0309",
                                    field.span,
                                    format!(
                                        "type `{}` has no fields",
                                        self.resolution.def(*def).name
                                    ),
                                );
                                (u32::MAX, field.name.clone(), Type::Error)
                            }
                        }
                    }
                    Type::Error => (u32::MAX, field.name.clone(), Type::Error),
                    other => {
                        self.error("E0309", field.span, format!("type `{other}` has no fields"));
                        (u32::MAX, field.name.clone(), Type::Error)
                    }
                };
                self.expr(
                    HirExprKind::Field {
                        base: Box::new(base),
                        index,
                        name,
                    },
                    ty,
                    span,
                )
            }
            ExprKind::Call { callee, args } => {
                let callee = self.check_expr(ctx, callee);
                let args: Vec<HirExpr> = args.iter().map(|arg| self.check_expr(ctx, arg)).collect();
                let (ty, type_args) = self.check_call(ctx, &callee, &args, span);
                self.expr(
                    HirExprKind::Call {
                        callee: Box::new(callee),
                        args,
                        type_args,
                    },
                    ty,
                    span,
                )
            }
            ExprKind::Block(block) => {
                let block = self.check_block(ctx, block);
                let ty = block.ty.clone();
                self.expr(HirExprKind::Block(block), ty, span)
            }
            ExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                let cond = self.check_expr(ctx, cond);
                self.expect_type(&Type::Bool, &cond, "an `if` condition must be `Bool`");
                let then_block = self.check_block(ctx, then_block);
                let else_branch = else_branch
                    .as_ref()
                    .map(|branch| Box::new(self.check_expr(ctx, branch)));
                let ty = match &else_branch {
                    Some(branch) => self.join(
                        &then_block.ty,
                        &branch.ty,
                        span,
                        "both branches of `if` must have the same type",
                    ),
                    None => {
                        self.coerce(
                            &Type::Unit,
                            &then_block.ty,
                            then_block.span,
                            "an `if` without `else` must have type `Unit`",
                        );
                        Type::Unit
                    }
                };
                self.expr(
                    HirExprKind::If {
                        cond: Box::new(cond),
                        then_block,
                        else_branch,
                    },
                    ty,
                    span,
                )
            }
            ExprKind::While { cond, body } => {
                let cond = self.check_expr(ctx, cond);
                self.expect_type(&Type::Bool, &cond, "a `while` condition must be `Bool`");
                ctx.loop_depth += 1;
                let body = self.check_block(ctx, body);
                ctx.loop_depth -= 1;
                self.coerce(
                    &Type::Unit,
                    &body.ty,
                    body.span,
                    "the body of `while` must have type `Unit`",
                );
                self.expr(
                    HirExprKind::While {
                        cond: Box::new(cond),
                        body,
                    },
                    Type::Unit,
                    span,
                )
            }
            ExprKind::For {
                binding,
                start,
                end,
                inclusive,
                body,
            } => {
                // The bounds are checked before the binding comes into scope.
                let start = self.check_expr(ctx, start);
                let end = self.check_expr(ctx, end);
                self.coerce(
                    &Type::Int,
                    &start.ty,
                    start.span,
                    "the start of a `for` range",
                );
                self.coerce(&Type::Int, &end.ty, end.span, "the end of a `for` range");
                ctx.push_scope();
                let local = ctx.push_local(LocalInfo {
                    name: binding.name.clone(),
                    ty: Type::Int,
                    // The loop variable is a fresh immutable binding per
                    // iteration; the increment is compiler-internal.
                    mutable: false,
                    span: binding.span,
                });
                let _ = ctx.insert(binding.name.clone(), local);
                ctx.loop_depth += 1;
                let body = self.check_block(ctx, body);
                ctx.loop_depth -= 1;
                ctx.pop_scope();
                self.coerce(
                    &Type::Unit,
                    &body.ty,
                    body.span,
                    "the body of `for` must have type `Unit`",
                );
                self.expr(
                    HirExprKind::For {
                        local,
                        name: binding.name.clone(),
                        start: Box::new(start),
                        end: Box::new(end),
                        inclusive: *inclusive,
                        body,
                    },
                    Type::Unit,
                    span,
                )
            }
            ExprKind::Return(value) => {
                let value = value
                    .as_ref()
                    .map(|value| Box::new(self.check_expr(ctx, value)));
                let actual = value.as_ref().map_or(Type::Unit, |value| value.ty.clone());
                let ret = ctx.ret.clone();
                self.coerce(&ret, &actual, span, "the return value");
                self.expr(HirExprKind::Return(value), Type::Never, span)
            }
            ExprKind::Break => {
                if ctx.loop_depth == 0 {
                    self.error("E0311", span, "`break` outside of a loop");
                }
                self.expr(HirExprKind::Break, Type::Never, span)
            }
            ExprKind::Continue => {
                if ctx.loop_depth == 0 {
                    self.error("E0311", span, "`continue` outside of a loop");
                }
                self.expr(HirExprKind::Continue, Type::Never, span)
            }
            ExprKind::Unary { op, operand } => {
                let operand = self.check_expr(ctx, operand);
                if *op == UnaryOp::RefMut {
                    self.check_mutable_borrow(ctx, &operand);
                }
                let ty = match op {
                    UnaryOp::Neg => {
                        if !matches!(operand.ty, Type::Int | Type::Error) {
                            self.error(
                                "E0307",
                                operand.span,
                                format!("unary `-` expects `Int`, found `{}`", operand.ty),
                            );
                        }
                        Type::Int
                    }
                    UnaryOp::Not => {
                        if !matches!(operand.ty, Type::Bool | Type::Error) {
                            self.error(
                                "E0307",
                                operand.span,
                                format!("unary `!` expects `Bool`, found `{}`", operand.ty),
                            );
                        }
                        Type::Bool
                    }
                    UnaryOp::Ref | UnaryOp::RefMut => {
                        if operand.ty.is_error() {
                            Type::Error
                        } else {
                            Type::Ref {
                                mutable: *op == UnaryOp::RefMut,
                                inner: Box::new(operand.ty.clone()),
                            }
                        }
                    }
                    UnaryOp::Deref => match &operand.ty {
                        Type::Ref { inner, .. } => (**inner).clone(),
                        Type::Error => Type::Error,
                        other => {
                            self.error(
                                "E0307",
                                operand.span,
                                format!("cannot dereference `{other}`: not a reference"),
                            );
                            Type::Error
                        }
                    },
                };
                self.expr(
                    HirExprKind::Unary {
                        op: *op,
                        operand: Box::new(operand),
                    },
                    ty,
                    span,
                )
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let lhs = self.check_expr(ctx, lhs);
                let rhs = self.check_expr(ctx, rhs);
                let ty = self.check_binary(*op, &lhs, &rhs, span);
                self.expr(
                    HirExprKind::Binary {
                        op: *op,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                    ty,
                    span,
                )
            }
            ExprKind::Match { scrutinee, arms } => self.check_match(ctx, scrutinee, arms, span),
            ExprKind::Error => self.error_expr(span),
        }
    }

    fn check_path(&mut self, ctx: &mut FnCtx, path: &ast::Path, span: Span) -> HirExpr {
        if path.segments.len() == 1
            && let Some(local) = ctx.lookup(&path.segments[0].name)
        {
            if !path.generic_args.is_empty() {
                self.error(
                    "E0703",
                    path.span,
                    "generic arguments cannot be applied to a local binding",
                );
            }
            let ty = ctx.local(local).ty.clone();
            return self.expr(HirExprKind::Local(local), ty, span);
        }
        match self
            .resolution
            .resolve_path(self.module, path, PathMode::Value)
        {
            Ok(PathTarget::Def(def)) => {
                let mut ty = self.def_types[def.0 as usize].clone();
                let mut args = Vec::new();
                if !path.generic_args.is_empty() {
                    let generic_params = self.resolution.def(def).generic_params.clone();
                    let name = self.resolution.def(def).name.clone();
                    if path.generic_args.len() != generic_params.len() {
                        self.error(
                            "E0702",
                            path.span,
                            format!(
                                "`{name}` expects {} type argument(s), found {}",
                                generic_params.len(),
                                path.generic_args.len()
                            ),
                        );
                    }
                    args = path
                        .generic_args
                        .iter()
                        .map(|arg| self.resolve_type(arg))
                        .collect();
                    args.resize(generic_params.len(), Type::Error);
                    args.truncate(generic_params.len());
                    let subst: HashMap<ParamId, Type> = generic_params
                        .iter()
                        .copied()
                        .zip(args.iter().cloned())
                        .collect();
                    ty = ty.substitute(&subst);
                }
                self.expr(HirExprKind::Item { def, args }, ty, span)
            }
            Ok(PathTarget::Module(_)) => {
                // Unreachable for `PathMode::Value`, kept for totality.
                self.error("E0301", span, "expected a value, found a module");
                self.error_expr(span)
            }
            Err(error) => {
                self.error("E0301", error.span, error.message);
                self.error_expr(span)
            }
        }
    }

    fn check_struct_expr(
        &mut self,
        ctx: &mut FnCtx,
        path: &ast::Path,
        fields: &[ast::FieldInit],
        span: Span,
    ) -> HirExpr {
        let def = match self
            .resolution
            .resolve_path(self.module, path, PathMode::Type)
        {
            Ok(PathTarget::Def(def)) => match self.resolution.def(def).kind {
                DefKind::Struct => Some(def),
                DefKind::Enum => {
                    self.error(
                        "E0305",
                        path.span,
                        "enum values are constructed with `Enum::Variant(..)`, not struct syntax",
                    );
                    None
                }
                DefKind::TypeAlias => {
                    self.error(
                        "E0305",
                        path.span,
                        "a type alias cannot be used as a struct constructor",
                    );
                    None
                }
                _ => {
                    self.error("E0305", path.span, "expected a struct type");
                    None
                }
            },
            Ok(PathTarget::Module(_)) => {
                self.error("E0305", path.span, "expected a struct type, found a module");
                None
            }
            Err(error) => {
                self.error("E0301", error.span, error.message);
                None
            }
        };

        let struct_name = def.map(|def| self.resolution.def(def).name.clone());
        let struct_fields = def.and_then(|def| self.struct_fields[def.0 as usize].clone());
        let generic_params = def
            .map(|def| self.resolution.def(def).generic_params.clone())
            .unwrap_or_default();

        // Explicit turbofish arguments, if any.
        let mut subst: HashMap<ParamId, Type> = HashMap::new();
        if !path.generic_args.is_empty() {
            if path.generic_args.len() != generic_params.len() {
                self.error(
                    "E0702",
                    path.span,
                    format!(
                        "`{}` expects {} type argument(s), found {}",
                        struct_name.as_deref().unwrap_or("<error>"),
                        generic_params.len(),
                        path.generic_args.len()
                    ),
                );
            }
            for (param, arg) in generic_params.iter().zip(path.generic_args.iter()) {
                let resolved = self.resolve_type(arg);
                subst.insert(*param, resolved);
            }
        }

        // First pass: check values and infer type arguments silently.
        let mut checked: Vec<(&ast::FieldInit, HirExpr)> = Vec::new();
        for init in fields {
            let value = self.check_expr(ctx, &init.value);
            if let Some(struct_fields) = &struct_fields
                && let Some(found) = struct_fields.iter().find(|f| f.name == init.name.name)
            {
                let _ = infer::unify(&found.ty, &value.ty, &mut subst);
            }
            checked.push((init, value));
        }

        // Every type parameter must be determined.
        for param in &generic_params {
            if !subst.contains_key(param) {
                self.error(
                    "E0705",
                    span,
                    format!(
                        "cannot infer type argument `?{}` of `{}`",
                        param.0,
                        struct_name.as_deref().unwrap_or("<error>")
                    ),
                );
                subst.insert(*param, Type::Error);
            }
        }

        // Second pass: field validation with substituted types.
        let mut hir_fields = Vec::new();
        let mut seen: Vec<String> = Vec::new();
        for (init, value) in checked {
            if seen.contains(&init.name.name) {
                self.error(
                    "E0302",
                    init.name.span,
                    format!("field `{}` is initialized multiple times", init.name.name),
                );
            }
            seen.push(init.name.name.clone());
            match &struct_fields {
                Some(struct_fields) => {
                    match struct_fields.iter().find(|f| f.name == init.name.name) {
                        Some(found) => {
                            let expected = found.ty.substitute(&subst);
                            self.coerce(
                                &expected,
                                &value.ty,
                                init.value.span,
                                "a struct field initializer",
                            );
                            hir_fields.push(HirFieldInit {
                                index: found.index,
                                name: init.name.name.clone(),
                                value,
                                span: init.span,
                            });
                        }
                        None => {
                            self.error(
                                "E0301",
                                init.name.span,
                                format!(
                                    "struct `{}` has no field `{}`",
                                    struct_name.as_deref().unwrap_or("<error>"),
                                    init.name.name
                                ),
                            );
                            hir_fields.push(HirFieldInit {
                                index: u32::MAX,
                                name: init.name.name.clone(),
                                value,
                                span: init.span,
                            });
                        }
                    }
                }
                None => hir_fields.push(HirFieldInit {
                    index: u32::MAX,
                    name: init.name.name.clone(),
                    value,
                    span: init.span,
                }),
            }
        }

        let Some(def) = def else {
            return self.error_expr(span);
        };
        if let Some(struct_fields) = &struct_fields {
            for field in struct_fields {
                if !seen.contains(&field.name) {
                    self.error(
                        "E0312",
                        span,
                        format!(
                            "missing field `{}` in initializer of `{}`",
                            field.name,
                            self.resolution.def(def).name
                        ),
                    );
                }
            }
        }

        let args: Vec<Type> = generic_params
            .iter()
            .map(|param| subst.get(param).cloned().unwrap_or(Type::Error))
            .collect();
        self.expr(
            HirExprKind::Struct {
                def,
                fields: hir_fields,
            },
            Type::Adt { def, args },
            span,
        )
    }

    fn check_match(
        &mut self,
        ctx: &mut FnCtx,
        scrutinee: &ast::Expr,
        arms: &[ast::MatchArm],
        span: Span,
    ) -> HirExpr {
        let scrutinee = self.check_expr(ctx, scrutinee);
        let scrutinee_ty = scrutinee.ty.clone();
        let mut hir_arms = Vec::new();
        let mut arm_pats: Vec<Pat> = Vec::new();
        let mut pattern_had_error = false;
        let mut result_ty: Option<Type> = None;

        for arm in arms {
            ctx.push_scope();
            let pattern = self.check_pattern(ctx, &arm.pattern, &scrutinee_ty);
            if pattern.ty.is_error() || matches!(pattern.kind, HirPatternKind::Error) {
                pattern_had_error = true;
            }
            let body = self.check_expr(ctx, &arm.body);
            ctx.pop_scope();

            result_ty = Some(match result_ty {
                None => body.ty.clone(),
                Some(previous) => self.join(
                    &previous,
                    &body.ty,
                    body.span,
                    "the arms of `match` must have the same type",
                ),
            });
            arm_pats.push(self.hir_pattern_to_pat(&pattern));
            hir_arms.push(HirMatchArm {
                pattern,
                body,
                span: arm.span,
            });
        }

        // Exhaustiveness and reachability. Skipped when patterns already
        // failed to check, to avoid cascading diagnostics.
        if !pattern_had_error && !scrutinee_ty.is_error() && scrutinee_ty != Type::Never {
            let (missing, unreachable) = {
                let info = CtorInfo {
                    enums: &self.enum_arities,
                };
                let matrix: Vec<Vec<Pat>> = arm_pats.iter().map(|pat| vec![pat.clone()]).collect();
                let missing = is_useful(&matrix, &[Pat::Wild], &info);
                let mut unreachable = Vec::new();
                let mut previous: Vec<Vec<Pat>> = Vec::new();
                for (index, pat) in arm_pats.iter().enumerate() {
                    if is_useful(&previous, std::slice::from_ref(pat), &info).is_none() {
                        unreachable.push(index);
                    }
                    previous.push(vec![pat.clone()]);
                }
                (missing, unreachable)
            };
            if let Some(witness) = missing {
                let rendered = self.render_pat(witness.first().unwrap_or(&Pat::Wild));
                self.error(
                    "E0601",
                    span,
                    format!("non-exhaustive `match`: pattern `{rendered}` is not covered"),
                );
            }
            for index in unreachable {
                self.warning("W0601", hir_arms[index].pattern.span, "unreachable pattern");
            }
        }

        let ty = result_ty.unwrap_or(Type::Never);
        self.expr(
            HirExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms: hir_arms,
            },
            ty,
            span,
        )
    }

    fn check_pattern(
        &mut self,
        ctx: &mut FnCtx,
        pattern: &ast::Pattern,
        expected: &Type,
    ) -> HirPattern {
        let span = pattern.span;
        match &pattern.kind {
            ast::PatternKind::Wildcard => HirPattern {
                kind: HirPatternKind::Wildcard,
                ty: expected.clone(),
                span,
            },
            ast::PatternKind::Int { value } => {
                self.coerce(expected, &Type::Int, span, "an integer pattern");
                HirPattern {
                    kind: HirPatternKind::Int(*value),
                    ty: Type::Int,
                    span,
                }
            }
            ast::PatternKind::Bool { value } => {
                self.coerce(expected, &Type::Bool, span, "a boolean pattern");
                HirPattern {
                    kind: HirPatternKind::Bool(*value),
                    ty: Type::Bool,
                    span,
                }
            }
            ast::PatternKind::Tuple(items) => {
                let element_types: Vec<Type> = match expected {
                    Type::Tuple(elements) if elements.len() == items.len() => elements.clone(),
                    Type::Unit if items.is_empty() => Vec::new(),
                    Type::Error => vec![Type::Error; items.len()],
                    other => {
                        self.error(
                            "E0603",
                            span,
                            format!(
                                "this pattern has {} element(s), but the scrutinee has type `{other}`",
                                items.len()
                            ),
                        );
                        vec![Type::Error; items.len()]
                    }
                };
                let patterns: Vec<HirPattern> = items
                    .iter()
                    .zip(element_types)
                    .map(|(item, ty)| self.check_pattern(ctx, item, &ty))
                    .collect();
                HirPattern {
                    kind: HirPatternKind::Tuple(patterns),
                    ty: expected.clone(),
                    span,
                }
            }
            ast::PatternKind::Path { path, args } => {
                self.check_path_pattern(ctx, path, args.as_deref(), expected, span)
            }
            ast::PatternKind::Error => HirPattern {
                kind: HirPatternKind::Error,
                ty: Type::Error,
                span,
            },
        }
    }

    fn check_path_pattern(
        &mut self,
        ctx: &mut FnCtx,
        path: &ast::Path,
        args: Option<&[ast::Pattern]>,
        expected: &Type,
        span: Span,
    ) -> HirPattern {
        if !path.generic_args.is_empty() {
            self.error(
                "E0703",
                path.span,
                "generic arguments are not allowed in patterns",
            );
        }
        // A bare single-segment name that does not resolve to a variant is a
        // fresh binding (`_` was already turned into a wildcard by the parser).
        if args.is_none() && path.segments.len() == 1 {
            let name = &path.segments[0].name;
            let resolved = self
                .resolution
                .resolve_path(self.module, path, PathMode::Value);
            let is_variant = matches!(
                resolved,
                Ok(PathTarget::Def(def))
                    if matches!(self.resolution.def(def).kind, DefKind::Variant(_))
            );
            if !is_variant {
                if let Ok(PathTarget::Def(def)) = resolved {
                    self.error(
                        "E0603",
                        span,
                        format!(
                            "`{name}` cannot be used as a pattern (it resolves to `{}`)",
                            self.resolution.def(def).name
                        ),
                    );
                    return error_pattern(span);
                }
                let local = ctx.push_local(LocalInfo {
                    name: name.clone(),
                    ty: expected.clone(),
                    mutable: false,
                    span: path.span,
                });
                let _ = ctx.insert(name.clone(), local);
                return HirPattern {
                    kind: HirPatternKind::Binding {
                        local,
                        name: name.clone(),
                    },
                    ty: expected.clone(),
                    span,
                };
            }
        }

        // Variant pattern.
        let variant = match self
            .resolution
            .resolve_path(self.module, path, PathMode::Value)
        {
            Ok(PathTarget::Def(def)) => def,
            Ok(PathTarget::Module(_)) => {
                self.error("E0603", span, "expected an enum variant, found a module");
                return error_pattern(span);
            }
            Err(error) => {
                self.error("E0301", error.span, error.message);
                return error_pattern(span);
            }
        };
        let DefKind::Variant(parent) = self.resolution.def(variant).kind else {
            self.error(
                "E0603",
                span,
                format!(
                    "`{}` is not an enum variant",
                    self.resolution.def(variant).name
                ),
            );
            return error_pattern(span);
        };
        let index = self
            .resolution
            .def(parent)
            .variant_defs
            .iter()
            .position(|candidate| *candidate == variant)
            .unwrap_or(0) as u32;

        // The scrutinee must be the variant's enum; its type arguments
        // instantiate the payload types.
        let generic_params = self.resolution.def(parent).generic_params.clone();
        let enum_args: Vec<Type> = match expected {
            Type::Adt { def, args } if *def == parent => args.clone(),
            Type::Error => vec![Type::Error; generic_params.len()],
            other => {
                self.error(
                    "E0603",
                    span,
                    format!(
                        "this pattern matches `{}`, but the scrutinee has type `{other}`",
                        self.resolution.def(parent).name
                    ),
                );
                vec![Type::Error; generic_params.len()]
            }
        };
        let subst: HashMap<ParamId, Type> = generic_params
            .iter()
            .copied()
            .zip(enum_args.iter().cloned())
            .collect();

        let payload: Vec<Type> = match &self.def_types[variant.0 as usize] {
            Type::Fn { params, .. } => params
                .iter()
                .map(|param| param.substitute(&subst))
                .collect(),
            _ => Vec::new(),
        };
        let variant_name = self.resolution.def(variant).name.clone();
        let mut hir_args = Vec::new();
        match args {
            Some(args) => {
                if args.len() != payload.len() {
                    self.error(
                        "E0603",
                        span,
                        format!(
                            "variant `{variant_name}` has {} field(s), but {} pattern(s) were given",
                            payload.len(),
                            args.len()
                        ),
                    );
                }
                for (arg, ty) in args.iter().zip(payload.iter()) {
                    hir_args.push(self.check_pattern(ctx, arg, ty));
                }
                for arg in args.iter().skip(payload.len()) {
                    hir_args.push(self.check_pattern(ctx, arg, &Type::Error));
                }
            }
            None => {
                if !payload.is_empty() {
                    self.error(
                        "E0603",
                        span,
                        format!(
                            "variant `{variant_name}` requires {} argument(s)",
                            payload.len()
                        ),
                    );
                }
            }
        }
        HirPattern {
            kind: HirPatternKind::Variant {
                def: variant,
                index,
                args: hir_args,
            },
            // Concrete for monomorphization; `Error` when the scrutinee was
            // not the right enum.
            ty: Type::Adt {
                def: parent,
                args: enum_args,
            },
            span,
        }
    }

    fn hir_pattern_to_pat(&self, pattern: &HirPattern) -> Pat {
        match &pattern.kind {
            HirPatternKind::Wildcard | HirPatternKind::Binding { .. } | HirPatternKind::Error => {
                Pat::Wild
            }
            HirPatternKind::Int(value) => Pat::Int(*value),
            HirPatternKind::Bool(value) => Pat::Bool(*value),
            HirPatternKind::Variant { def, index, args } => {
                // The matrix algorithm reasons about the enum, not the variant.
                let enum_def = match self.resolution.def(*def).kind {
                    DefKind::Variant(parent) => parent,
                    _ => *def,
                };
                Pat::Variant {
                    def: enum_def,
                    index: *index,
                    args: args
                        .iter()
                        .map(|arg| self.hir_pattern_to_pat(arg))
                        .collect(),
                }
            }
            HirPatternKind::Tuple(items) => Pat::Tuple(
                items
                    .iter()
                    .map(|item| self.hir_pattern_to_pat(item))
                    .collect(),
            ),
        }
    }

    fn render_pat(&self, pat: &Pat) -> String {
        match pat {
            Pat::Wild => "_".to_string(),
            Pat::Bool(value) => value.to_string(),
            Pat::Int(value) => value.to_string(),
            Pat::Variant { def, index, args } => {
                let enum_def = self.resolution.def(*def);
                let variant_name = enum_def
                    .variant_defs
                    .get(*index as usize)
                    .map(|variant| self.resolution.def(*variant).name.clone())
                    .unwrap_or_else(|| format!("variant{index}"));
                let mut text = format!("{}::{variant_name}", enum_def.name);
                if !args.is_empty() {
                    text.push('(');
                    for (position, arg) in args.iter().enumerate() {
                        if position > 0 {
                            text.push_str(", ");
                        }
                        text.push_str(&self.render_pat(arg));
                    }
                    text.push(')');
                }
                text
            }
            Pat::Tuple(items) => {
                let inner = items
                    .iter()
                    .map(|item| self.render_pat(item))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("({inner})")
            }
        }
    }

    /// Checks a call and infers the callee's type arguments from the actual
    /// arguments (or takes them from an explicit turbofish on the callee).
    /// Returns the result type and the instantiation arguments.
    fn check_call(
        &mut self,
        ctx: &FnCtx,
        callee: &HirExpr,
        args: &[HirExpr],
        span: Span,
    ) -> (Type, Vec<Type>) {
        let Type::Fn { params, ret } = &callee.ty else {
            if callee.ty.is_error() {
                return (Type::Error, Vec::new());
            }
            self.error(
                "E0308",
                callee.span,
                format!("expected a function, found `{}`", callee.ty),
            );
            return (Type::Error, Vec::new());
        };
        let params = params.clone();
        let ret = (**ret).clone();

        if args.len() != params.len() {
            self.error(
                "E0306",
                span,
                format!(
                    "this call takes {} argument{}, but {} {} supplied",
                    params.len(),
                    if params.len() == 1 { "" } else { "s" },
                    args.len(),
                    if args.len() == 1 { "was" } else { "were" },
                ),
            );
        }

        // The callee's parameters in declaration order. For direct calls the
        // declaration is authoritative; for indirect calls they are collected
        // from the function type.
        let mut type_params: Vec<ParamId> = Vec::new();
        let mut subst: HashMap<ParamId, Type> = HashMap::new();
        let mut item_callee = false;
        if let HirExprKind::Item {
            def,
            args: explicit,
        } = &callee.kind
        {
            item_callee = true;
            type_params = self.resolution.def(*def).generic_params.clone();
            for (param, arg) in type_params.iter().zip(explicit.iter()) {
                subst.insert(*param, arg.clone());
            }
        } else {
            infer::collect_params(&ret, &mut type_params);
            for param in &params {
                infer::collect_params(param, &mut type_params);
            }
        }

        // Infer silently; mismatches are reported once by the coercion pass.
        for (param, arg) in params.iter().zip(args.iter()) {
            let _ = infer::unify(param, &arg.ty, &mut subst);
        }

        // Every parameter of the callee must be determined.
        for param in &type_params {
            if subst.contains_key(param) {
                continue;
            }
            if let Some((_, name)) = ctx.generics.iter().find(|(id, _)| id == param) {
                // Recursive instantiation with the enclosing function's own
                // rigid parameter: `T` instantiates to `T`.
                subst.insert(
                    *param,
                    Type::Param(ParamRef {
                        id: *param,
                        name: name.clone(),
                    }),
                );
            } else {
                self.error(
                    "E0705",
                    span,
                    format!("cannot infer type argument `?{}` of this call", param.0),
                );
                subst.insert(*param, Type::Error);
            }
        }

        for (index, (param, arg)) in params.iter().zip(args.iter()).enumerate() {
            let expected = param.substitute(&subst);
            self.coerce(
                &expected,
                &arg.ty,
                arg.span,
                &format!("argument {} of this call", index + 1),
            );
        }

        let type_args: Vec<Type> = if item_callee {
            type_params
                .iter()
                .map(|param| subst.get(param).cloned().unwrap_or(Type::Error))
                .collect()
        } else {
            Vec::new()
        };
        (ret.substitute(&subst), type_args)
    }

    fn check_mutable_borrow(&mut self, ctx: &FnCtx, operand: &HirExpr) {
        let mut current = operand;
        let mut saw_deref = false;
        loop {
            match &current.kind {
                HirExprKind::Field { base, .. } => current = base,
                HirExprKind::Unary {
                    op: UnaryOp::Deref,
                    operand: inner,
                } => {
                    saw_deref = true;
                    if !matches!(inner.ty, Type::Ref { mutable: true, .. }) {
                        self.error(
                            "E0910",
                            operand.span,
                            "cannot borrow through a shared reference as mutable",
                        );
                    }
                    current = inner;
                }
                HirExprKind::Local(local) => {
                    // Through a dereference the reference's mutability is what
                    // matters, not the binding's.
                    if !saw_deref && !ctx.local(*local).mutable {
                        let binding = ctx.local(*local);
                        let name = binding.name.clone();
                        let location = self.location(self.module, binding.span);
                        self.error_with_note(
                            "E0910",
                            operand.span,
                            format!(
                                "cannot borrow `{name}` as mutable: the binding is not declared `mut`"
                            ),
                            format!("the binding at {location} is immutable"),
                        );
                    }
                    break;
                }
                _ => break,
            }
        }
    }

    fn check_binary(&mut self, op: BinaryOp, lhs: &HirExpr, rhs: &HirExpr, span: Span) -> Type {
        match op {
            // `Text + Text` concatenates; other `+` operands are integers.
            BinaryOp::Add if lhs.ty == Type::Text && rhs.ty == Type::Text => Type::Text,
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
                self.require_int(lhs, op);
                self.require_int(rhs, op);
                Type::Int
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                self.require_int(lhs, op);
                self.require_int(rhs, op);
                Type::Bool
            }
            BinaryOp::Eq | BinaryOp::Ne => {
                if lhs.ty.is_error() || rhs.ty.is_error() {
                    return Type::Bool;
                }
                if lhs.ty != rhs.ty {
                    self.error(
                        "E0307",
                        span,
                        format!("cannot compare `{}` with `{}`", lhs.ty, rhs.ty),
                    );
                } else if !matches!(lhs.ty, Type::Int | Type::Bool | Type::Text) {
                    self.error(
                        "E0307",
                        span,
                        format!("equality is not supported for `{}` yet", lhs.ty),
                    );
                }
                Type::Bool
            }
            BinaryOp::And | BinaryOp::Or => {
                self.require_bool(lhs, op);
                self.require_bool(rhs, op);
                Type::Bool
            }
        }
    }

    fn require_int(&mut self, expr: &HirExpr, op: BinaryOp) {
        if !matches!(expr.ty, Type::Int | Type::Error) {
            self.error(
                "E0307",
                expr.span,
                format!(
                    "`{}` expects `Int` operands, found `{}`",
                    op_str(op),
                    expr.ty
                ),
            );
        }
    }

    fn require_bool(&mut self, expr: &HirExpr, op: BinaryOp) {
        if !matches!(expr.ty, Type::Bool | Type::Error) {
            self.error(
                "E0307",
                expr.span,
                format!(
                    "`{}` expects `Bool` operands, found `{}`",
                    op_str(op),
                    expr.ty
                ),
            );
        }
    }

    // -- type relations ---------------------------------------------------------

    /// Checks that `actual` may be used where `expected` is required.
    fn coerce(&mut self, expected: &Type, actual: &Type, span: Span, context: &str) -> Type {
        if expected.is_error() {
            return actual.clone();
        }
        if actual.is_error() {
            return expected.clone();
        }
        if matches!(actual, Type::Never) {
            return expected.clone();
        }
        if expected == actual {
            return expected.clone();
        }
        self.error_with_note(
            "E0304",
            span,
            format!("type mismatch: expected `{expected}`, found `{actual}`"),
            format!("while checking {context}"),
        );
        Type::Error
    }

    /// Joins the types of two branches that must agree.
    fn join(&mut self, a: &Type, b: &Type, span: Span, context: &str) -> Type {
        if a.is_error() {
            return b.clone();
        }
        if b.is_error() {
            return a.clone();
        }
        if matches!(a, Type::Never) {
            return b.clone();
        }
        if matches!(b, Type::Never) {
            return a.clone();
        }
        if a == b {
            return a.clone();
        }
        self.error_with_note(
            "E0304",
            span,
            format!("type mismatch: `{a}` and `{b}` are incompatible"),
            context.to_string(),
        );
        Type::Error
    }

    fn expect_type(&mut self, expected: &Type, expr: &HirExpr, context: &str) {
        self.coerce(expected, &expr.ty, expr.span, context);
    }

    // -- assembly ----------------------------------------------------------------

    fn finish(self) -> CheckOutput {
        let defs = self
            .resolution
            .defs
            .iter()
            .map(|def| DefInfo {
                name: def.name.clone(),
                kind: def.kind,
                span: def.span,
                module: def.module,
                generic_params: def.generic_params.clone(),
            })
            .collect();
        let modules = self
            .resolution
            .modules
            .iter()
            .enumerate()
            .map(|(index, module)| HirModule {
                id: module.id,
                name: module.name.clone(),
                path: module.path.display().to_string(),
                imports: module.imports.clone(),
                items: self.items[index].iter().flatten().cloned().collect(),
            })
            .collect();
        CheckOutput {
            hir: HirProgram { modules, defs },
            diagnostics: self.diagnostics,
            theorems: self.theorems,
            contracts: self.contracts,
        }
    }
}

struct FnCtx {
    ret: Type,
    /// The enclosing function's generic parameters (id, name): rigid inside
    /// the body.
    generics: Vec<(ParamId, String)>,
    params: Vec<HirParam>,
    locals: Vec<LocalInfo>,
    scopes: Vec<HashMap<String, LocalId>>,
    loop_depth: usize,
}

impl FnCtx {
    fn new(ret: Type, generics: Vec<(ParamId, String)>) -> Self {
        FnCtx {
            ret,
            generics,
            params: Vec::new(),
            locals: Vec::new(),
            scopes: vec![HashMap::new()],
            loop_depth: 0,
        }
    }

    fn push_local(&mut self, info: LocalInfo) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(info);
        id
    }

    fn local(&self, id: LocalId) -> &LocalInfo {
        &self.locals[id.0 as usize]
    }

    fn lookup(&self, name: &str) -> Option<LocalId> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name).copied())
    }

    fn insert(&mut self, name: String, id: LocalId) -> Option<LocalId> {
        self.scopes
            .last_mut()
            .expect("at least one scope")
            .insert(name, id)
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }
}

fn error_pattern(span: Span) -> HirPattern {
    HirPattern {
        kind: HirPatternKind::Error,
        ty: Type::Error,
        span,
    }
}

fn op_str(op: BinaryOp) -> &'static str {
    use BinaryOp::*;
    match op {
        Or => "||",
        And => "&&",
        Eq => "==",
        Ne => "!=",
        Lt => "<",
        Le => "<=",
        Gt => ">",
        Ge => ">=",
        Add => "+",
        Sub => "-",
        Mul => "*",
        Div => "/",
        Rem => "%",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sema::SemaOutput;
    use crate::test_support::{analyze_files, analyze_one};

    fn assert_ok(source: &str) -> SemaOutput {
        let out = analyze_one(source);
        assert!(
            out.diagnostics.is_empty(),
            "unexpected diagnostics for {source:?}: {:?}",
            out.diagnostics
        );
        out
    }

    fn codes(out: &SemaOutput) -> Vec<&'static str> {
        out.diagnostics.iter().map(|d| d.diag.code).collect()
    }

    fn fn_item(out: &SemaOutput) -> &HirFn {
        out.hir.modules[0]
            .items
            .iter()
            .find_map(|item| match item {
                HirItem::Fn(f) => Some(f),
                _ => None,
            })
            .expect("a function item")
    }

    // -- name resolution -----------------------------------------------------

    #[test]
    fn resolves_locals_and_params() {
        let out = assert_ok("fn main(a: Int) -> Int { let b = a; b }");
        let tail = fn_item(&out).body.tail.as_ref().unwrap();
        assert!(matches!(tail.kind, HirExprKind::Local(LocalId(1))));
    }

    #[test]
    fn nested_scopes_and_shadowing() {
        let out = assert_ok("fn main() -> Int { let x = 1; { let x = true; }; x }");
        let tail = fn_item(&out).body.tail.as_ref().unwrap();
        assert!(
            matches!(tail.kind, HirExprKind::Local(LocalId(0))),
            "the tail must resolve to the outer `x`"
        );
    }

    #[test]
    fn duplicate_parameter_reports_error() {
        let out = analyze_one("fn main(a: Int, a: Bool) {}");
        assert!(codes(&out).contains(&"E0302"));
    }

    #[test]
    fn unresolved_identifier_reports_error() {
        let out = analyze_one("fn main() { missing }");
        assert!(codes(&out).contains(&"E0301"));
    }

    #[test]
    fn duplicate_item_reports_error() {
        let out = analyze_one("fn foo() {} fn foo() {}");
        assert!(codes(&out).contains(&"E0302"));
    }

    #[test]
    fn module_reference_resolves() {
        let out = analyze_files(&[
            (
                "main.q",
                "mod geometry; use geometry::area; fn main() -> Int { area(2, 3) }",
            ),
            ("geometry.q", "fn area(w: Int, h: Int) -> Int { w * h }"),
        ]);
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
        assert_eq!(out.hir.modules.len(), 2);
        assert_eq!(out.hir.modules[0].imports.len(), 1);
        assert_eq!(out.hir.modules[0].imports[0].name, "area");
    }

    #[test]
    fn qualified_module_call_resolves_without_import() {
        let out = analyze_files(&[
            (
                "main.q",
                "mod geometry; fn main() -> Int { geometry::area(2, 3) }",
            ),
            ("geometry.q", "fn area(w: Int, h: Int) -> Int { w * h }"),
        ]);
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    }

    #[test]
    fn missing_module_file_reports_error() {
        let out = analyze_files(&[("main.q", "mod nope;")]);
        assert!(codes(&out).contains(&"E0301"));
    }

    #[test]
    fn module_cycle_reports_error() {
        let out = analyze_files(&[("main.q", "mod a;"), ("a.q", "mod b;"), ("b.q", "mod a;")]);
        assert!(codes(&out).contains(&"E0303"));
    }

    #[test]
    fn import_of_unknown_item_reports_error() {
        let out = analyze_files(&[
            ("main.q", "mod geometry; use geometry::nope;"),
            ("geometry.q", "fn area() {}"),
        ]);
        assert!(codes(&out).contains(&"E0301"));
    }

    // -- type checking ---------------------------------------------------------

    #[test]
    fn let_annotation_must_match() {
        let out = analyze_one("fn main() { let x: Int = true; }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn bool_int_binary_mismatch() {
        let out = analyze_one("fn main() -> Int { 1 + true }");
        assert!(codes(&out).contains(&"E0307"));
    }

    #[test]
    fn call_arity_mismatch() {
        let out = analyze_one("fn add(a: Int, b: Int) -> Int { a + b } fn main() { add(1); }");
        assert!(codes(&out).contains(&"E0306"));
    }

    #[test]
    fn call_argument_type_mismatch() {
        let out = analyze_one("fn f(a: Int) {} fn main() { f(true); }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn return_type_mismatch() {
        let out = analyze_one("fn main() -> Int { true }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn if_branches_must_agree() {
        let out = analyze_one("fn main() { let x = if true { 1 } else { false }; }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn if_condition_must_be_bool() {
        let out = analyze_one("fn main() { if 1 { } }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn while_body_must_be_unit() {
        let out = analyze_one("fn main() { while true { 1 } }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn text_operations_typecheck() {
        assert_ok("fn main() -> Text { \"a\" + \"b\" }");
        assert_ok("fn main() -> Bool { \"a\" == \"b\" }");
        assert_ok("fn main() -> Bool { \"a\" != \"b\" }");
        let out = analyze_one("fn main() -> Text { \"a\" + 1 }");
        assert!(codes(&out).contains(&"E0307"));
        let out = analyze_one("fn main() -> Bool { \"a\" == 1 }");
        assert!(codes(&out).contains(&"E0307"));
        let out = analyze_one("fn main() -> Bool { \"a\" < \"b\" }");
        assert!(codes(&out).contains(&"E0307"));
    }

    #[test]
    fn text_borrows_are_checked() {
        assert_ok("fn take(t: &Text) -> Int { 1 } fn main() -> Int { let a = \"x\"; take(&a) }");
        let out = analyze_one(
            "fn take(t: &mut Text) -> Int { 1 } fn main() -> Int { let a = \"x\"; take(&mut a) }",
        );
        assert!(codes(&out).contains(&"E0910"));
    }

    #[test]
    fn interpolation_and_to_string_typecheck() {
        assert_ok("fn main() { let n = 3; println(\"n={n}\"); }");
        assert_ok("fn main() { let s = to_string(true); let t = to_string(\"x\"); }");
        let out = analyze_one("struct P { x: Int } fn main(p: P) { let s = to_string(p); }");
        assert!(codes(&out).contains(&"E0304"), "{:?}", out.diagnostics);
        let out = analyze_one("fn main() { println(\"{missing}\"); }");
        assert!(codes(&out).contains(&"E0301"), "{:?}", out.diagnostics);
    }

    #[test]
    fn input_is_text() {
        assert_ok("fn main() -> Text { input() }");
        assert_ok("fn main() { let name = input(); println(name); }");
        let out = analyze_one("fn main() { let x: Int = input(); }");
        assert!(codes(&out).contains(&"E0304"), "{:?}", out.diagnostics);
    }

    #[test]
    fn print_accepts_printable_scalars() {
        assert_ok("fn main() { print(1); println(true); print(\"text\"); }");
        let out = analyze_one("struct P { x: Int } fn main() { print(P { x: 1 }); }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn for_bounds_must_be_int() {
        let out = analyze_one("fn main() { for i in true..3 { }; }");
        assert!(codes(&out).contains(&"E0304"));
        let out = analyze_one("fn main() { for i in 0..false { }; }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn for_body_must_be_unit() {
        let out = analyze_one("fn main() { for i in 0..3 { i } }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn for_binding_is_immutable_and_scoped() {
        let out = analyze_one("fn main() { for i in 0..3 { i = 1; }; }");
        assert!(codes(&out).contains(&"E0801"));
        // The binding does not escape the loop.
        let out = analyze_one("fn main() { for i in 0..3 { }; i }");
        assert!(codes(&out).contains(&"E0301"));
    }

    #[test]
    fn for_binding_is_not_in_scope_for_its_bounds() {
        // The end bound `i` is the outer binding, not the loop variable.
        let out = assert_ok(
            "fn main() -> Int { let i = 5; let mut sum = 0; for i in 0..i { sum += i; }; sum }",
        );
        let for_expr = fn_item(&out)
            .body
            .stmts
            .iter()
            .find_map(|stmt| match stmt {
                HirStmt::Expr(expr) if matches!(expr.kind, HirExprKind::For { .. }) => Some(expr),
                _ => None,
            })
            .expect("for statement");
        let HirExprKind::For { local, end, .. } = &for_expr.kind else {
            unreachable!()
        };
        let HirExprKind::Local(end_local) = end.kind else {
            panic!("expected the end bound to be a local");
        };
        assert_ne!(
            end_local, *local,
            "the end bound must not bind to the loop variable"
        );
    }

    #[test]
    fn for_body_allows_break_and_continue() {
        assert_ok(
            "fn main() { for i in 0..3 { if i == 1 { continue; }; if i == 2 { break; }; }; }",
        );
    }

    #[test]
    fn if_let_and_while_let_type_flow() {
        assert_ok(
            "enum O { S(Int), N } \
             fn main(o: O) -> Int { if let O::S(x) = o { x } else { 0 } }",
        );
        assert_ok(
            "enum O { S(Int), N } \
             fn main() { let mut o = O::S(1); while let O::S(x) = o { o = O::N; }; }",
        );
    }

    #[test]
    fn if_let_binding_type_is_checked() {
        let out = analyze_one(
            "enum O { S(Int), N } \
             fn main(o: O) -> Bool { if let O::S(x) = o { x } else { false } }",
        );
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn compound_assignment_requires_a_mutable_place() {
        let out = analyze_one("fn main() { let x = 1; x += 1; }");
        assert!(codes(&out).contains(&"E0801"));
        assert_ok("fn main() { let mut x = 1; x += 1; }");
    }

    #[test]
    fn compound_assignment_is_int_only() {
        let out = analyze_one("fn main() { let mut x = true; x += 1; }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn struct_literal_checks_fields() {
        let out = analyze_one("struct P { x: Int } fn main() { let p = P { x: true }; }");
        assert!(codes(&out).contains(&"E0304"));
        let out = analyze_one("struct P { x: Int } fn main() { let p = P { y: 1 }; }");
        assert!(codes(&out).contains(&"E0301"));
        let out = analyze_one("struct P { x: Int } fn main() { let p = P {}; }");
        assert!(codes(&out).contains(&"E0312"));
    }

    #[test]
    fn field_access_resolves() {
        let out = assert_ok("struct P { x: Int } fn main(p: P) -> Int { p.x }");
        let tail = fn_item(&out).body.tail.as_ref().unwrap();
        let HirExprKind::Field { index, .. } = &tail.kind else {
            panic!("expected field access");
        };
        assert_eq!(*index, 0);
    }

    #[test]
    fn unknown_field_reports_error() {
        let out = analyze_one("struct P { x: Int } fn main(p: P) -> Int { p.y }");
        assert!(codes(&out).contains(&"E0309"));
    }

    #[test]
    fn enum_variants_resolve() {
        let out = assert_ok(
            "enum Color { Red, Rgb(Int, Int, Int) } \
             fn main() -> Color { Color::Rgb(1, 2, 3) }",
        );
        assert!(out.diagnostics.is_empty());
        let out = assert_ok("enum Color { Red } fn main() -> Color { Color::Red }");
        assert!(out.diagnostics.is_empty());
    }

    #[test]
    fn type_alias_expands() {
        assert_ok("type Number = Int; fn main() -> Number { 1 }");
    }

    #[test]
    fn cyclic_alias_reports_error() {
        let out = analyze_one("type A = B; type B = A;");
        assert!(codes(&out).contains(&"E0303"));
    }

    #[test]
    fn duplicate_struct_field_reports_error() {
        let out = analyze_one("struct P { x: Int, x: Bool }");
        assert!(codes(&out).contains(&"E0302"));
    }

    #[test]
    fn const_initializer_checks() {
        let out = analyze_one("const A: Int = true;");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn contract_requires_bool() {
        let out = analyze_one("fn f(x: Int) -> Int requires x ensures result > x { x }");
        assert!(codes(&out).contains(&"E0304"));
    }

    #[test]
    fn contract_ensures_sees_result() {
        // `result` resolves, but the arithmetic postcondition is beyond QPT's
        // propositional logic, so it is honestly UNPROVEN.
        let out = analyze_one("fn f(x: Int) -> Int ensures result > x { x + 1 }");
        assert!(codes(&out).contains(&"W0302"), "{:?}", out.diagnostics);
        assert_eq!(out.contracts.len(), 1);
        assert_eq!(out.contracts[0].status, qpt::VerificationStatus::Unproven);
    }

    // -- contract obligations ---------------------------------------------------

    fn contract_statuses(out: &SemaOutput) -> Vec<qpt::VerificationStatus> {
        out.contracts.iter().map(|o| o.status).collect()
    }

    #[test]
    fn contract_obligations_are_verified_by_qpt() {
        let out = analyze_one("fn f(a: Bool) requires a ensures a { }");
        assert!(!codes(&out).contains(&"W0302"), "{:?}", out.diagnostics);
        assert!(!codes(&out).contains(&"E1007"), "{:?}", out.diagnostics);
        assert_eq!(
            contract_statuses(&out),
            vec![qpt::VerificationStatus::Verified]
        );
        assert!(out.contracts[0].proof.is_some());
    }

    #[test]
    fn contract_propositional_rules_are_used() {
        for source in [
            "fn f(a: Bool, b: Bool) requires a && b ensures a { }",
            "fn f(a: Bool, b: Bool) requires a ensures a || b { }",
            // Host implication is `!a || b` (there is no `->` on `Bool`).
            "fn f(a: Bool, b: Bool) requires !a || b requires a ensures b { }",
            // Inconsistent preconditions entail anything.
            "fn f() requires false ensures false { }",
        ] {
            let out = analyze_one(source);
            assert_eq!(
                contract_statuses(&out),
                vec![qpt::VerificationStatus::Verified],
                "{source}: {:?}",
                out.diagnostics
            );
        }
    }

    #[test]
    fn contract_refutation_is_invalid() {
        let out = analyze_one("fn f() ensures false { }");
        assert_eq!(
            contract_statuses(&out),
            vec![qpt::VerificationStatus::Invalid]
        );
        assert!(
            out.contracts[0].refuted,
            "invalidity comes from a refutation"
        );
        assert!(codes(&out).contains(&"E1007"), "{:?}", out.diagnostics);
    }

    #[test]
    fn contract_without_proof_is_unproven() {
        let out = analyze_one("fn f(a: Bool, b: Bool) ensures b { }");
        assert_eq!(
            contract_statuses(&out),
            vec![qpt::VerificationStatus::Unproven]
        );
        assert!(codes(&out).contains(&"W0302"), "{:?}", out.diagnostics);
        assert!(out.contracts[0].countermodel.is_some());
    }

    #[test]
    fn contract_atoms_respect_mutation() {
        let mutated =
            analyze_one("fn f(x: Int) -> Int requires x > 0 ensures x > 0 { x = x - 1; x }");
        assert_eq!(
            mutated.contracts[0].status,
            qpt::VerificationStatus::Unproven
        );

        let stable = analyze_one("fn f(x: Int) -> Int requires x > 0 ensures x > 0 { x }");
        assert_eq!(
            stable.contracts[0].status,
            qpt::VerificationStatus::Verified
        );

        // Mutation through a `&mut` parameter is not stable either.
        let borrowed = analyze_one("fn f(r: &mut Int) requires *r > 0 ensures *r > 0 { *r = 5; }");
        assert_eq!(
            borrowed.contracts[0].status,
            qpt::VerificationStatus::Unproven
        );
    }

    #[test]
    fn inconsistent_preconditions_are_flagged_as_vacuous() {
        let out = analyze_one("fn f(a: Bool) requires a requires !a ensures a { }");
        assert_eq!(out.contracts[0].status, qpt::VerificationStatus::Verified);
        assert!(
            out.contracts[0].vacuous,
            "QPT proved ⊥ from the preconditions"
        );
        let out = analyze_one("fn f(a: Bool) requires a ensures a { }");
        assert!(!out.contracts[0].vacuous);
    }

    #[test]
    fn multiple_contracts_are_separate_obligations() {
        let out =
            analyze_one("fn f(a: Bool, b: Bool) requires a requires b ensures a ensures b { }");
        assert_eq!(out.contracts.len(), 2);
        assert!(
            out.contracts
                .iter()
                .all(|o| o.status == qpt::VerificationStatus::Verified),
            "{:?}",
            out.diagnostics
        );
        assert_eq!(out.contracts[0].assumptions.len(), 2);
    }

    #[test]
    fn contract_result_is_post_only() {
        let out =
            analyze_one("fn f(x: Int) -> Int requires result > 0 ensures result > x { x + 1 }");
        assert!(codes(&out).contains(&"E0301"), "{:?}", out.diagnostics);
    }

    #[test]
    fn contract_expressions_must_be_bool() {
        let out = analyze_one("fn f() ensures 1 { }");
        assert!(codes(&out).contains(&"E0304"), "{:?}", out.diagnostics);
    }

    #[test]
    fn contract_expressions_must_not_mutate() {
        let out = analyze_one("fn f(x: Int) requires { x = 1; true } { }");
        assert!(codes(&out).contains(&"E1008"), "{:?}", out.diagnostics);
        let out =
            analyze_one("fn g(x: &mut Int) { } fn f(x: Int) requires { g(&mut x); true } { }");
        assert!(codes(&out).contains(&"E1008"), "{:?}", out.diagnostics);
    }

    #[test]
    fn generic_and_recursive_contracts() {
        let generic = analyze_one("fn id<T>(a: Bool) -> Bool requires a ensures a { a }");
        assert!(
            contract_statuses(&generic)
                .iter()
                .all(|status| *status == qpt::VerificationStatus::Verified),
            "{:?}",
            generic.diagnostics
        );
        let recursive = analyze_one(
            "fn count(n: Int, a: Bool) -> Int requires a ensures a { \
                 if n > 0 { count(n - 1, a) } else { 0 } }",
        );
        assert!(
            contract_statuses(&recursive)
                .iter()
                .all(|status| *status == qpt::VerificationStatus::Verified),
            "{:?}",
            recursive.diagnostics
        );
        // The recursive call's precondition is checked too.
        assert!(
            recursive
                .contracts
                .iter()
                .any(|obligation| obligation.call_site.is_some())
        );
    }

    // -- call-site preconditions ------------------------------------------------

    fn first_call(out: &SemaOutput) -> &super::contracts::ContractObligation {
        out.contracts
            .iter()
            .find(|obligation| obligation.call_site.is_some())
            .expect("a call-site obligation")
    }

    #[test]
    fn call_site_preconditions_use_branch_facts() {
        let out = analyze_one(
            "fn positive(value: Int) requires value > 0 { } \
             fn main() { let x = 5; if x > 0 { positive(x); }; }",
        );
        let call = first_call(&out);
        assert_eq!(
            call.status,
            qpt::VerificationStatus::Verified,
            "{:?}",
            out.diagnostics
        );
        assert_eq!(call.expression, "(x > 0)");
    }

    #[test]
    fn call_site_facts_do_not_escape_branches() {
        let out = analyze_one(
            "fn positive(value: Int) requires value > 0 { } \
             fn main() { let x = 5; if x > 0 { }; positive(x); }",
        );
        assert_eq!(first_call(&out).status, qpt::VerificationStatus::Unproven);
    }

    #[test]
    fn call_site_facts_are_killed_by_mutation() {
        for source in [
            // Assignment.
            "fn positive(value: Int) requires value > 0 { } \
             fn main() { let mut x = 5; if x > 0 { x = -1; positive(x); }; }",
            // Mutable borrow (the callee may mutate).
            "fn reset(x: &mut Int) { } fn positive(value: Int) requires value > 0 { } \
             fn main() { let mut x = 5; if x > 0 { reset(&mut x); positive(x); }; }",
        ] {
            let out = analyze_one(source);
            assert_eq!(
                first_call(&out).status,
                qpt::VerificationStatus::Unproven,
                "stale fact was used: {source}"
            );
        }
    }

    #[test]
    fn call_site_refutation_is_invalid() {
        let out = analyze_one(
            "fn positive(value: Int) requires value > 0 { } \
             fn main() { let x = 5; if x > 0 { } else { positive(x); }; }",
        );
        let call = first_call(&out);
        assert_eq!(call.status, qpt::VerificationStatus::Invalid);
        assert!(call.refuted);
        assert!(codes(&out).contains(&"E1009"), "{:?}", out.diagnostics);
    }

    #[test]
    fn call_site_obligations_cover_multiple_preconditions() {
        let out = analyze_one(
            "fn between(low: Int, high: Int) requires low < high requires low > 0 { } \
             fn main() { let a = 1; let b = 2; if a < b { between(a, b); }; }",
        );
        let calls: Vec<_> = out
            .contracts
            .iter()
            .filter(|obligation| obligation.call_site.is_some())
            .collect();
        assert_eq!(calls.len(), 2);
        assert_eq!(calls[0].status, qpt::VerificationStatus::Verified);
        assert_eq!(calls[1].status, qpt::VerificationStatus::Unproven);
    }

    #[test]
    fn calls_without_contracts_generate_nothing() {
        let out = analyze_one("fn plain(x: Int) -> Int { x } fn main() { plain(1); }");
        assert!(out.contracts.is_empty());
    }

    #[test]
    fn call_site_substitution_uses_caller_locals() {
        let out = analyze_one(
            "fn needs(v: Int) requires v > 0 { } \
             fn main() { let x = 1; { let x = -1; needs(x); }; }",
        );
        let call = first_call(&out);
        // The shadowed local is disambiguated, never the callee's `v`.
        assert!(call.expression.contains("x#"), "{}", call.expression);
        assert!(!call.expression.contains('v'), "{}", call.expression);
    }

    #[test]
    fn generic_call_sites_are_checked() {
        let out = analyze_one(
            "fn needs<T>(v: Bool) requires v { } \
             fn main() { let a = true; if a { needs::<Int>(a); }; }",
        );
        let call = first_call(&out);
        assert_eq!(call.status, qpt::VerificationStatus::Verified);
        assert!(
            call.call_site
                .as_ref()
                .unwrap()
                .callee
                .contains("needs<Int>")
        );
    }

    #[test]
    fn nested_calls_are_each_checked() {
        let out = analyze_one(
            "fn pos(x: Int) -> Int requires x > 0 { x } \
             fn main() { let x = 5; if x > 0 { pos(pos(x)); }; }",
        );
        assert_eq!(
            out.contracts
                .iter()
                .filter(|obligation| obligation.call_site.is_some())
                .count(),
            2
        );
    }

    #[test]
    fn call_site_facts_inside_loops() {
        let out = analyze_one(
            "fn positive(value: Int) requires value > 0 { } \
             fn main() { let x = 5; while x > 0 { positive(x); }; }",
        );
        assert_eq!(first_call(&out).status, qpt::VerificationStatus::Verified);
    }

    #[test]
    fn constant_arguments_stay_unproven_without_arithmetic() {
        // QPT has no arithmetic theory: even a satisfied constant predicate is
        // not proven, and a violated one is not refuted. Never INVALID.
        let out = analyze_one(
            "fn positive(value: Int) requires value > 0 { } \
             fn main() { positive(1); positive(-1); }",
        );
        let calls: Vec<_> = out
            .contracts
            .iter()
            .filter(|obligation| obligation.call_site.is_some())
            .collect();
        assert_eq!(calls.len(), 2);
        assert!(
            calls
                .iter()
                .all(|obligation| obligation.status == qpt::VerificationStatus::Unproven)
        );
    }

    #[test]
    fn call_site_vacuous_preconditions() {
        let out = analyze_one(
            "fn positive(value: Int) requires value > 0 { } \
             fn main(a: Bool) requires a requires !a { positive(0); }",
        );
        let call = first_call(&out);
        assert_eq!(call.status, qpt::VerificationStatus::Verified);
        assert!(call.vacuous);
    }

    // -- error recovery and unsupported constructs ------------------------------

    #[test]
    fn match_binds_variables() {
        let out = assert_ok("fn main(x: Int) -> Int { match x { n => n + 1 } }");
        let tail = fn_item(&out).body.tail.as_ref().unwrap();
        let HirExprKind::Match { arms, .. } = &tail.kind else {
            panic!("expected a match expression");
        };
        assert_eq!(arms.len(), 1);
        assert!(matches!(
            arms[0].pattern.kind,
            HirPatternKind::Binding { .. }
        ));
    }

    #[test]
    fn match_on_enum_with_payload() {
        assert_ok(
            "enum Option { Some(Int), None } \
             fn unwrap_or(o: Option, fallback: Int) -> Int { \
                 match o { Option::Some(v) => v, Option::None => fallback } }",
        );
    }

    #[test]
    fn non_exhaustive_match_reports_error() {
        let out = analyze_one(
            "enum Color { Red, Green } \
             fn f(c: Color) -> Int { match c { Color::Red => 1 } }",
        );
        assert!(codes(&out).contains(&"E0601"), "{:?}", out.diagnostics);
    }

    #[test]
    fn wildcard_makes_match_exhaustive() {
        assert_ok(
            "enum Color { Red, Green } \
             fn f(c: Color) -> Int { match c { Color::Red => 1, _ => 0 } }",
        );
    }

    #[test]
    fn int_match_without_wildcard_is_non_exhaustive() {
        let out = analyze_one("fn main(x: Int) -> Int { match x { 0 => 1, 1 => 2 } }");
        assert!(codes(&out).contains(&"E0601"), "{:?}", out.diagnostics);
        assert_ok("fn main(x: Int) -> Int { match x { 0 => 1, _ => 2 } }");
    }

    #[test]
    fn unreachable_pattern_warns() {
        let out = analyze_one("fn main(x: Int) -> Int { match x { _ => 1, 2 => 3 } }");
        assert!(codes(&out).contains(&"W0601"), "{:?}", out.diagnostics);
    }

    #[test]
    fn match_arms_must_agree() {
        let out = analyze_one("fn main(x: Bool) -> Int { match x { true => 1, false => false } }");
        assert!(codes(&out).contains(&"E0304"), "{:?}", out.diagnostics);
    }

    #[test]
    fn variant_payload_arity_is_checked() {
        let out = analyze_one(
            "enum E { A(Int, Bool) } \
             fn f(e: E) -> Int { match e { E::A(x) => 1 } }",
        );
        assert!(codes(&out).contains(&"E0603"), "{:?}", out.diagnostics);
    }

    #[test]
    fn nested_patterns_are_exhaustive() {
        assert_ok(
            "enum E { A(Int, Bool), B } \
             fn f(e: E) -> Int { \
                 match e { E::A(0, true) => 1, E::A(n, false) => n, \
                           E::A(_, true) => 2, E::B => 3 } }",
        );
    }

    #[test]
    fn tuple_patterns() {
        assert_ok(
            "fn main(pair: (Bool, Int)) -> Int { \
                 match pair { (true, n) => n, (false, _) => 0 } }",
        );
    }

    #[test]
    fn bindings_are_scoped_to_the_arm() {
        let out = analyze_one("fn main(x: Int) -> Int { match x { n => n }; n }");
        assert!(codes(&out).contains(&"E0301"), "{:?}", out.diagnostics);
    }

    #[test]
    fn assignment_updates_mutable_binding() {
        assert_ok("fn main() -> Int { let mut x = 1; x = 2; x }");
    }

    #[test]
    fn assignment_to_immutable_binding_is_rejected() {
        let out = analyze_one("fn main() { let x = 1; x = 2; }");
        assert!(codes(&out).contains(&"E0801"), "{:?}", out.diagnostics);
    }

    #[test]
    fn shadowing_resets_mutability() {
        let out = analyze_one("fn main() { let mut x = 1; let x = 2; x = 3; }");
        assert!(codes(&out).contains(&"E0801"), "{:?}", out.diagnostics);
    }

    #[test]
    fn parameters_are_immutable() {
        let out = analyze_one("fn main(x: Int) { x = 1; }");
        assert!(codes(&out).contains(&"E0801"), "{:?}", out.diagnostics);
    }

    #[test]
    fn assignment_to_unknown_variable_is_rejected() {
        let out = analyze_one("fn main() { missing = 1; }");
        assert!(codes(&out).contains(&"E0301"), "{:?}", out.diagnostics);
    }

    #[test]
    fn invalid_assignment_targets_are_rejected() {
        let out = analyze_one("fn main() { 10 = 1; }");
        assert!(codes(&out).contains(&"E0802"), "{:?}", out.diagnostics);
        let out = analyze_one("fn f() -> Int { 1 } fn main() { f() = 1; }");
        assert!(codes(&out).contains(&"E0802"), "{:?}", out.diagnostics);
    }

    #[test]
    fn field_assignment_requires_mutable_root() {
        let out = analyze_one("struct P { x: Int } fn main() { let p = P { x: 1 }; p.x = 2; }");
        assert!(codes(&out).contains(&"E0801"), "{:?}", out.diagnostics);
    }

    #[test]
    fn field_assignment_type_mismatch() {
        let out =
            analyze_one("struct P { x: Int } fn main() { let mut p = P { x: 1 }; p.x = true; }");
        assert!(codes(&out).contains(&"E0304"), "{:?}", out.diagnostics);
    }

    #[test]
    fn mutable_borrow_requires_mutable_binding() {
        let out = analyze_one("fn main() -> Int { let value = 10; let r = &mut value; r; 1 }");
        assert!(codes(&out).contains(&"E0910"), "{:?}", out.diagnostics);
        assert_ok("fn main() -> Int { let mut value = 10; let r = &mut value; r; 1 }");
    }

    #[test]
    fn assignment_records_a_place_in_hir() {
        let out = assert_ok("struct P { x: Int } fn main() { let mut p = P { x: 1 }; p.x = 2; }");
        let main = fn_named(&out, "main");
        let HirStmt::Assign(assign) = main.body.stmts.last().unwrap() else {
            panic!("expected an assignment");
        };
        assert_eq!(assign.place.projection.len(), 1);
        assert_eq!(assign.place.ty, Type::Int);
    }

    fn fn_named<'a>(out: &'a SemaOutput, name: &str) -> &'a HirFn {
        out.hir.modules[0]
            .items
            .iter()
            .find_map(|item| match item {
                HirItem::Fn(f) if f.name == name => Some(f),
                _ => None,
            })
            .unwrap_or_else(|| panic!("no function named {name}"))
    }

    #[test]
    fn generic_function_typechecks_and_infers() {
        let out = assert_ok(
            "fn identity<T>(value: T) -> T { value } \
             fn main() -> Int { identity(42) }",
        );
        let main = fn_named(&out, "main");
        let tail = main.body.tail.as_ref().unwrap();
        let HirExprKind::Call { type_args, .. } = &tail.kind else {
            panic!("expected a call");
        };
        assert_eq!(type_args, &vec![Type::Int]);
    }

    #[test]
    fn explicit_turbofish_arguments() {
        assert_ok(
            "fn identity<T>(value: T) -> T { value } \
             fn main() -> Bool { identity::<Bool>(true) }",
        );
    }

    #[test]
    fn wrong_generic_arity_reports_error() {
        let out = analyze_one(
            "fn identity<T>(value: T) -> T { value } \
             fn main() -> Int { identity::<Int, Bool>(1) }",
        );
        assert!(codes(&out).contains(&"E0702"), "{:?}", out.diagnostics);
    }

    #[test]
    fn generic_parameters_are_rigid_in_bodies() {
        let out = analyze_one("fn bad<T>(x: T) -> Int { x + 1 }");
        assert!(codes(&out).contains(&"E0307"), "{:?}", out.diagnostics);
    }

    #[test]
    fn generic_struct_construction_infers_arguments() {
        let out = assert_ok(
            "struct Pair<T, U> { first: T, second: U } \
             fn main() -> Int { let p = Pair { first: 1, second: true }; p.first }",
        );
        let main = fn_named(&out, "main");
        let HirStmt::Let(stmt) = &main.body.stmts[0] else {
            panic!("expected let");
        };
        match &stmt.ty {
            Type::Adt { def, args } => {
                assert_eq!(out.hir.defs[def.0 as usize].name, "Pair");
                assert_eq!(args, &vec![Type::Int, Type::Bool]);
            }
            other => panic!("expected Pair, got {other}"),
        }
    }

    #[test]
    fn unconstrained_generic_construction_reports_error() {
        let out = analyze_one("struct Marker<T> { x: Int } fn main() { let m = Marker { x: 1 }; }");
        assert!(codes(&out).contains(&"E0705"), "{:?}", out.diagnostics);
    }

    #[test]
    fn generic_enum_payloads_are_substituted_from_the_scrutinee() {
        assert_ok(
            "enum Option<T> { Some(T), None } \
             fn unwrap_or(o: Option<Int>, fallback: Int) -> Int { \
                 match o { Option::Some(v) => v, Option::None => fallback } }",
        );
    }

    #[test]
    fn generic_return_type_must_match() {
        let out = analyze_one(
            "fn identity<T>(value: T) -> T { value } \
             fn main() -> Bool { identity(1) }",
        );
        assert!(codes(&out).contains(&"E0304"), "{:?}", out.diagnostics);
    }

    #[test]
    fn recursive_generic_call_typechecks() {
        assert_ok("fn count<T>(x: T) -> Int { count(x) }");
    }

    #[test]
    fn theorem_without_proof_warns() {
        let out = analyze_one("theorem t(A: prop): A -> A { }");
        assert!(codes(&out).contains(&"W0301"), "{:?}", out.diagnostics);
        // A kernel-verified theorem produces no warning.
        let out = analyze_one("theorem t(A: prop): A -> A { intro a: A { exact a; } }");
        assert!(!codes(&out).contains(&"W0301"), "{:?}", out.diagnostics);
    }

    #[test]
    fn break_outside_loop_reports_error() {
        let out = analyze_one("fn main() { break; }");
        assert!(codes(&out).contains(&"E0311"));
    }

    #[test]
    fn unresolved_name_does_not_cascade() {
        let out = analyze_one("fn main() -> Int { missing + 1 }");
        assert_eq!(out.diagnostics.len(), 1, "{:?}", out.diagnostics);
    }

    #[test]
    fn hir_preserves_spans() {
        let src = "fn main() -> Int { 1 + 2 }";
        let out = assert_ok(src);
        let tail = fn_item(&out).body.tail.as_ref().unwrap();
        assert_eq!(&src[tail.span.range()], "1 + 2");
    }

    #[test]
    fn multiple_independent_errors_are_reported() {
        let out = analyze_one("fn main() { let a: Int = true; let b = missing; let c: Bool = 1; }");
        assert_eq!(out.diagnostics.len(), 3, "{:?}", out.diagnostics);
    }
}
