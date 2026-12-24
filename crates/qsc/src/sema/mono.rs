//! Monomorphization: generic HIR → concrete HIR.
//!
//! This is a separate compiler phase between type checking and MIR lowering.
//! It collects the reachable instances of generic functions and ADTs starting
//! from every non-generic item, specializes them, and rewrites all references
//! so the result contains no type parameters.
//!
//! # Instance identity
//!
//! An instance is keyed by `(definition, type arguments)`. Type arguments are
//! canonicalized first (nested ADTs are themselves replaced by their
//! instances), so two identical instantiations always map to the same
//! instance. The worklist is FIFO and ids are assigned in discovery order, so
//! the output is deterministic.
//!
//! # Expansion safety
//!
//! Instances are cached before their body is processed (recursion terminates),
//! and two limits bound runaway expansion (`max_depth`, `max_instances`).
//! When a limit is hit, a diagnostic is reported and further instantiations of
//! that definition use `Type::Error` arguments, which collapse to a single
//! cached instance and therefore terminate.

use std::collections::{HashMap, HashSet, VecDeque};

use crate::diag::Span;
use crate::hir::{
    DefId, DefInfo, DefKind, HirBlock, HirConst, HirEnum, HirExpr, HirExprKind, HirField,
    HirFieldInit, HirFn, HirItem, HirLet, HirMatchArm, HirModule, HirParam, HirPattern,
    HirPatternKind, HirProgram, HirStmt, HirStruct, HirVariant, LocalInfo, ModuleId, ParamId, Type,
};

use super::SemaDiagnostic;

#[derive(Clone, Copy, Debug)]
pub struct MonoLimits {
    /// Maximum nesting depth of instances.
    pub max_depth: usize,
    /// Maximum number of instances of functions and ADTs.
    pub max_instances: usize,
}

impl Default for MonoLimits {
    fn default() -> Self {
        MonoLimits {
            max_depth: 32,
            max_instances: 512,
        }
    }
}

pub struct MonoOutput {
    pub program: HirProgram,
    pub diagnostics: Vec<SemaDiagnostic>,
}

pub fn monomorphize(hir: &HirProgram, limits: MonoLimits) -> MonoOutput {
    let monomorphizer = Monomorphizer {
        input: hir,
        output_defs: Vec::new(),
        instances: HashMap::new(),
        generic_instances: 0,
        variant_instances: HashMap::new(),
        queue: VecDeque::new(),
        processed: HashSet::new(),
        diagnostics: Vec::new(),
        limits,
        current_depth: 0,
        limit_reported: false,
        output_items: Vec::new(),
        item_index: HashMap::new(),
        current_module: ModuleId(0),
    };
    monomorphizer.run()
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct InstanceKey {
    def: DefId,
    args: Vec<Type>,
}

#[derive(Clone, Debug)]
struct WorkItem {
    key: InstanceKey,
    depth: usize,
}

struct Monomorphizer<'a> {
    input: &'a HirProgram,
    output_defs: Vec<DefInfo>,
    instances: HashMap<InstanceKey, DefId>,
    /// Instances with at least one type argument. Non-generic functions are
    /// bounded by the source program, so only generic expansion is limited.
    generic_instances: usize,
    variant_instances: HashMap<InstanceKey, DefId>,
    queue: VecDeque<WorkItem>,
    processed: HashSet<InstanceKey>,
    diagnostics: Vec<SemaDiagnostic>,
    limits: MonoLimits,
    current_depth: usize,
    limit_reported: bool,
    output_items: Vec<(DefId, ModuleId, HirItem)>,
    /// Item lookup by definition, built once from the input HIR.
    item_index: HashMap<DefId, (ModuleId, &'a HirItem)>,
    current_module: ModuleId,
}

impl Monomorphizer<'_> {
    fn run(mut self) -> MonoOutput {
        self.index_items();
        self.seed();
        while let Some(work) = self.queue.pop_front() {
            if !self.processed.insert(work.key.clone()) {
                continue;
            }
            self.current_depth = work.depth;
            self.process(&work.key);
        }
        self.finish()
    }

    fn index_items(&mut self) {
        let input = self.input;
        for module in &input.modules {
            for item in &module.items {
                if let Some(def) = item_def(item) {
                    self.item_index.insert(def, (module.id, item));
                }
            }
        }
    }

    fn seed(&mut self) {
        let input = self.input;
        for module in &input.modules {
            for item in &module.items {
                let Some(def) = item_def(item) else { continue };
                let data = &input.defs[def.0 as usize];
                let executable = matches!(
                    data.kind,
                    DefKind::Fn | DefKind::Const | DefKind::Struct | DefKind::Enum
                );
                if executable && data.generic_params.is_empty() {
                    self.ensure(def, Vec::new());
                }
            }
        }
    }

    fn error(
        &mut self,
        module: ModuleId,
        code: &'static str,
        span: Span,
        message: impl Into<String>,
    ) {
        self.diagnostics.push(SemaDiagnostic {
            module,
            diag: crate::diag::Diag::error(code, span, message),
        });
    }

    fn ensure(&mut self, def: DefId, args: Vec<Type>) -> DefId {
        let input = self.input;
        let data = &input.defs[def.0 as usize];
        if matches!(data.kind, DefKind::Variant(_)) {
            return self.ensure_variant(def, args);
        }
        let arity = data.generic_params.len();
        let key = InstanceKey { def, args };
        if let Some(existing) = self.instances.get(&key) {
            return *existing;
        }
        if key.args.len() != arity {
            let message = format!(
                "`{}` expects {arity} type argument(s), found {}",
                data.name,
                key.args.len()
            );
            let module = data.module;
            let span = data.span;
            self.error(module, "E0707", span, message);
            let mut args = key.args.clone();
            args.resize(arity, Type::Error);
            args.truncate(arity);
            return self.ensure(def, args);
        }
        if self.generic_instances >= self.limits.max_instances
            || self.current_depth >= self.limits.max_depth
        {
            self.report_limit();
            let error_key = InstanceKey {
                def,
                args: vec![Type::Error; arity],
            };
            if let Some(existing) = self.instances.get(&error_key) {
                return *existing;
            }
            let id = self.new_instance(&error_key);
            self.queue.push_back(WorkItem {
                key: error_key,
                depth: 0,
            });
            return id;
        }
        let id = self.new_instance(&key);
        self.queue.push_back(WorkItem {
            key,
            depth: self.current_depth + 1,
        });
        id
    }

    fn ensure_variant(&mut self, variant: DefId, args: Vec<Type>) -> DefId {
        let input = self.input;
        let parent = match input.defs[variant.0 as usize].kind {
            DefKind::Variant(parent) => parent,
            _ => return self.ensure(variant, args),
        };
        let key = InstanceKey { def: variant, args };
        if let Some(existing) = self.variant_instances.get(&key) {
            return *existing;
        }
        let enum_instance = self.ensure(parent, key.args.clone());
        let data = &input.defs[variant.0 as usize];
        let id = DefId(self.output_defs.len() as u32);
        let enum_name = self.output_defs[enum_instance.0 as usize].name.clone();
        self.output_defs.push(DefInfo {
            name: format!("{enum_name}::{}", data.name),
            kind: DefKind::Variant(enum_instance),
            span: data.span,
            module: data.module,
            generic_params: Vec::new(),
        });
        self.variant_instances.insert(key, id);
        id
    }

    fn report_limit(&mut self) {
        if self.limit_reported {
            return;
        }
        self.limit_reported = true;
        let module = ModuleId(0);
        self.error(
            module,
            "E0706",
            Span::default(),
            format!(
                "monomorphization limit reached (max_depth={}, max_instances={}); \
                 further instantiations use `<error>` types",
                self.limits.max_depth, self.limits.max_instances
            ),
        );
    }

    fn new_instance(&mut self, key: &InstanceKey) -> DefId {
        let input = self.input;
        let data = &input.defs[key.def.0 as usize];
        let id = DefId(self.output_defs.len() as u32);
        let name = if key.args.is_empty() {
            data.name.clone()
        } else {
            format!(
                "{}<{}>",
                data.name,
                key.args
                    .iter()
                    .map(|arg| arg.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        self.output_defs.push(DefInfo {
            name,
            kind: data.kind,
            span: data.span,
            module: data.module,
            generic_params: Vec::new(),
        });
        if !key.args.is_empty() {
            self.generic_instances += 1;
        }
        self.instances.insert(key.clone(), id);
        id
    }

    fn process(&mut self, key: &InstanceKey) {
        let Some(def) = self.instances.get(key).copied() else {
            return;
        };
        let Some((module, item)) = self.item_index.get(&key.def).copied() else {
            return;
        };
        self.current_module = module;
        let generic_params = self.input.defs[key.def.0 as usize].generic_params.clone();
        let subst: HashMap<ParamId, Type> = generic_params
            .iter()
            .copied()
            .zip(key.args.iter().cloned())
            .collect();
        match item {
            HirItem::Fn(decl) => {
                let hir = self.rewrite_fn(def, decl, &subst);
                self.output_items.push((def, module, HirItem::Fn(hir)));
            }
            HirItem::Const(decl) => {
                let ty = self.rewrite_type(&decl.ty, &subst);
                let value = self.rewrite_expr(&decl.value, &subst);
                let hir = HirConst {
                    def,
                    name: self.output_defs[def.0 as usize].name.clone(),
                    ty,
                    value,
                    span: decl.span,
                };
                self.output_items.push((def, module, HirItem::Const(hir)));
            }
            HirItem::Struct(decl) => {
                let fields = decl
                    .fields
                    .iter()
                    .map(|field| HirField {
                        index: field.index,
                        name: field.name.clone(),
                        ty: self.rewrite_type(&field.ty, &subst),
                        span: field.span,
                    })
                    .collect();
                let hir = HirStruct {
                    def,
                    name: self.output_defs[def.0 as usize].name.clone(),
                    fields,
                    span: decl.span,
                };
                self.output_items.push((def, module, HirItem::Struct(hir)));
            }
            HirItem::Enum(decl) => {
                let mut variants = Vec::new();
                for variant in &decl.variants {
                    let variant_def = self.ensure_variant(variant.def, key.args.clone());
                    let fields = variant
                        .fields
                        .iter()
                        .map(|field| self.rewrite_type(field, &subst))
                        .collect();
                    variants.push(HirVariant {
                        def: variant_def,
                        name: variant.name.clone(),
                        fields,
                        span: variant.span,
                    });
                }
                let hir = HirEnum {
                    def,
                    name: self.output_defs[def.0 as usize].name.clone(),
                    variants,
                    span: decl.span,
                };
                self.output_items.push((def, module, HirItem::Enum(hir)));
            }
            HirItem::TypeAlias(_) | HirItem::Theorem(_) => {}
        }
    }

    // -- rewriting -----------------------------------------------------------

    fn rewrite_type(&mut self, ty: &Type, subst: &HashMap<ParamId, Type>) -> Type {
        match ty {
            Type::Param(param) => match subst.get(&param.id) {
                Some(replacement) => self.rewrite_type(replacement, subst),
                None => {
                    let module = self.current_module;
                    self.error(
                        module,
                        "E0708",
                        crate::diag::Span::default(),
                        format!(
                            "type parameter `{}` is still unresolved after monomorphization",
                            param.name
                        ),
                    );
                    Type::Error
                }
            },
            Type::Tuple(elems) => Type::Tuple(
                elems
                    .iter()
                    .map(|elem| self.rewrite_type(elem, subst))
                    .collect(),
            ),
            Type::Fn { params, ret } => Type::Fn {
                params: params
                    .iter()
                    .map(|param| self.rewrite_type(param, subst))
                    .collect(),
                ret: Box::new(self.rewrite_type(ret, subst)),
            },
            Type::Ref { mutable, inner } => Type::Ref {
                mutable: *mutable,
                inner: Box::new(self.rewrite_type(inner, subst)),
            },
            Type::Adt { def, args } => {
                // Keys stay in input space: concrete types have a single
                // representation there. The returned type is the instance.
                let key_args: Vec<Type> =
                    args.iter().map(|arg| substitute_deep(arg, subst)).collect();
                let instance = self.ensure(*def, key_args);
                Type::Adt {
                    def: instance,
                    args: Vec::new(),
                }
            }
            other => other.clone(),
        }
    }

    fn rewrite_fn(&mut self, def: DefId, decl: &HirFn, subst: &HashMap<ParamId, Type>) -> HirFn {
        let params = decl
            .params
            .iter()
            .map(|param| HirParam {
                local: param.local,
                name: param.name.clone(),
                ty: self.rewrite_type(&param.ty, subst),
                span: param.span,
            })
            .collect();
        let ret = self.rewrite_type(&decl.ret, subst);
        let requires = decl
            .requires
            .iter()
            .map(|expr| self.rewrite_expr(expr, subst))
            .collect();
        let ensures = decl
            .ensures
            .iter()
            .map(|expr| self.rewrite_expr(expr, subst))
            .collect();
        let body = self.rewrite_block(&decl.body, subst);
        let locals = decl
            .locals
            .iter()
            .map(|local| LocalInfo {
                name: local.name.clone(),
                ty: self.rewrite_type(&local.ty, subst),
                mutable: local.mutable,
                span: local.span,
            })
            .collect();
        HirFn {
            def,
            name: self.output_defs[def.0 as usize].name.clone(),
            params,
            ret,
            requires,
            ensures,
            body,
            locals,
            span: decl.span,
        }
    }

    fn rewrite_block(&mut self, block: &HirBlock, subst: &HashMap<ParamId, Type>) -> HirBlock {
        let stmts = block
            .stmts
            .iter()
            .map(|stmt| match stmt {
                HirStmt::Let(stmt) => HirStmt::Let(HirLet {
                    local: stmt.local,
                    name: stmt.name.clone(),
                    mutable: stmt.mutable,
                    ty: self.rewrite_type(&stmt.ty, subst),
                    init: self.rewrite_expr(&stmt.init, subst),
                    span: stmt.span,
                }),
                HirStmt::Expr(expr) => HirStmt::Expr(self.rewrite_expr(expr, subst)),
                HirStmt::Print(stmt) => HirStmt::Print(crate::hir::HirPrint {
                    value: self.rewrite_expr(&stmt.value, subst),
                    newline: stmt.newline,
                    span: stmt.span,
                }),
                HirStmt::Assign(stmt) => HirStmt::Assign(crate::hir::HirAssign {
                    place: crate::hir::HirPlace {
                        local: stmt.place.local,
                        projection: stmt.place.projection.clone(),
                        ty: self.rewrite_type(&stmt.place.ty, subst),
                        span: stmt.place.span,
                    },
                    value: self.rewrite_expr(&stmt.value, subst),
                    span: stmt.span,
                }),
            })
            .collect();
        let tail = block
            .tail
            .as_ref()
            .map(|tail| Box::new(self.rewrite_expr(tail, subst)));
        let ty = self.rewrite_type(&block.ty, subst);
        HirBlock {
            stmts,
            tail,
            ty,
            span: block.span,
        }
    }

    fn rewrite_expr(&mut self, expr: &HirExpr, subst: &HashMap<ParamId, Type>) -> HirExpr {
        // Item references and calls must apply their own instantiation to
        // their type before the caller's substitution: a callee's parameters
        // are not the caller's.
        match &expr.kind {
            HirExprKind::Item { def, args } => {
                return self.rewrite_item_expr(expr, *def, args, subst);
            }
            HirExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                return self.rewrite_call_expr(expr, callee, args, type_args, subst);
            }
            _ => {}
        }
        let ty = self.rewrite_type(&expr.ty, subst);
        let kind = match &expr.kind {
            HirExprKind::Int(value) => HirExprKind::Int(*value),
            HirExprKind::Bool(value) => HirExprKind::Bool(*value),
            HirExprKind::Str(value) => HirExprKind::Str(value.clone()),
            HirExprKind::Input => HirExprKind::Input,
            HirExprKind::ToText(inner) => {
                HirExprKind::ToText(Box::new(self.rewrite_expr(inner, subst)))
            }
            HirExprKind::Local(local) => HirExprKind::Local(*local),
            HirExprKind::Item { .. } => unreachable!("handled before the generic path"),
            HirExprKind::Tuple(elems) => HirExprKind::Tuple(
                elems
                    .iter()
                    .map(|elem| self.rewrite_expr(elem, subst))
                    .collect(),
            ),
            HirExprKind::Struct { def, fields } => {
                let substituted = substitute_deep(&expr.ty, subst);
                let args = match &substituted {
                    Type::Adt { args, .. } => args.clone(),
                    _ => Vec::new(),
                };
                let new_def = self.instantiate_adt_ref(*def, args, expr.span);
                let fields = fields
                    .iter()
                    .map(|field| HirFieldInit {
                        index: field.index,
                        name: field.name.clone(),
                        value: self.rewrite_expr(&field.value, subst),
                        span: field.span,
                    })
                    .collect();
                HirExprKind::Struct {
                    def: new_def,
                    fields,
                }
            }
            HirExprKind::Field { base, index, name } => HirExprKind::Field {
                base: Box::new(self.rewrite_expr(base, subst)),
                index: *index,
                name: name.clone(),
            },
            HirExprKind::Call { .. } => unreachable!("handled before the generic path"),
            HirExprKind::Block(block) => HirExprKind::Block(self.rewrite_block(block, subst)),
            HirExprKind::If {
                cond,
                then_block,
                else_branch,
            } => HirExprKind::If {
                cond: Box::new(self.rewrite_expr(cond, subst)),
                then_block: self.rewrite_block(then_block, subst),
                else_branch: else_branch
                    .as_ref()
                    .map(|branch| Box::new(self.rewrite_expr(branch, subst))),
            },
            HirExprKind::Match { scrutinee, arms } => HirExprKind::Match {
                scrutinee: Box::new(self.rewrite_expr(scrutinee, subst)),
                arms: arms
                    .iter()
                    .map(|arm| HirMatchArm {
                        pattern: self.rewrite_pattern(&arm.pattern, subst),
                        body: self.rewrite_expr(&arm.body, subst),
                        span: arm.span,
                    })
                    .collect(),
            },
            HirExprKind::While { cond, body } => HirExprKind::While {
                cond: Box::new(self.rewrite_expr(cond, subst)),
                body: self.rewrite_block(body, subst),
            },
            HirExprKind::For {
                local,
                name,
                start,
                end,
                inclusive,
                body,
            } => HirExprKind::For {
                local: *local,
                name: name.clone(),
                start: Box::new(self.rewrite_expr(start, subst)),
                end: Box::new(self.rewrite_expr(end, subst)),
                inclusive: *inclusive,
                body: self.rewrite_block(body, subst),
            },
            HirExprKind::Return(value) => HirExprKind::Return(
                value
                    .as_ref()
                    .map(|value| Box::new(self.rewrite_expr(value, subst))),
            ),
            HirExprKind::Break => HirExprKind::Break,
            HirExprKind::Continue => HirExprKind::Continue,
            HirExprKind::Unary { op, operand } => HirExprKind::Unary {
                op: *op,
                operand: Box::new(self.rewrite_expr(operand, subst)),
            },
            HirExprKind::Binary { op, lhs, rhs } => HirExprKind::Binary {
                op: *op,
                lhs: Box::new(self.rewrite_expr(lhs, subst)),
                rhs: Box::new(self.rewrite_expr(rhs, subst)),
            },
            HirExprKind::Error => HirExprKind::Error,
        };
        HirExpr {
            kind,
            ty,
            span: expr.span,
        }
    }

    fn rewrite_item_expr(
        &mut self,
        expr: &HirExpr,
        def: DefId,
        args: &[Type],
        subst: &HashMap<ParamId, Type>,
    ) -> HirExpr {
        let instantiation: Vec<Type> = args.iter().map(|arg| substitute_deep(arg, subst)).collect();
        let new_def = self.instantiate_ref(def, instantiation.clone(), expr.span);
        let inst_subst: HashMap<ParamId, Type> = self.input.defs[def.0 as usize]
            .generic_params
            .iter()
            .copied()
            .zip(instantiation)
            .collect();
        let ty = expr.ty.substitute(&inst_subst);
        let ty = self.rewrite_type(&ty, subst);
        HirExpr {
            kind: HirExprKind::Item {
                def: new_def,
                args: Vec::new(),
            },
            ty,
            span: expr.span,
        }
    }

    fn rewrite_call_expr(
        &mut self,
        expr: &HirExpr,
        callee: &HirExpr,
        args: &[HirExpr],
        type_args: &[Type],
        subst: &HashMap<ParamId, Type>,
    ) -> HirExpr {
        // Instantiation in input space; it may still contain caller params.
        let raw_instantiation: Vec<Type> = type_args
            .iter()
            .map(|arg| substitute_deep(arg, subst))
            .collect();
        let callee = match &callee.kind {
            HirExprKind::Item { def, .. } => {
                let new_def = self.instantiate_ref(*def, raw_instantiation.clone(), callee.span);
                let inst_subst: HashMap<ParamId, Type> = self.input.defs[def.0 as usize]
                    .generic_params
                    .iter()
                    .copied()
                    .zip(raw_instantiation)
                    .collect();
                let callee_ty = callee.ty.substitute(&inst_subst);
                let callee_ty = self.rewrite_type(&callee_ty, subst);
                HirExpr {
                    kind: HirExprKind::Item {
                        def: new_def,
                        args: Vec::new(),
                    },
                    ty: callee_ty,
                    span: callee.span,
                }
            }
            _ => self.rewrite_expr(callee, subst),
        };
        let args = args
            .iter()
            .map(|arg| self.rewrite_expr(arg, subst))
            .collect();
        let ty = self.rewrite_type(&expr.ty, subst);
        HirExpr {
            kind: HirExprKind::Call {
                callee: Box::new(callee),
                args,
                type_args: Vec::new(),
            },
            ty,
            span: expr.span,
        }
    }

    fn rewrite_pattern(
        &mut self,
        pattern: &HirPattern,
        subst: &HashMap<ParamId, Type>,
    ) -> HirPattern {
        let ty = self.rewrite_type(&pattern.ty, subst);
        let kind = match &pattern.kind {
            HirPatternKind::Wildcard => HirPatternKind::Wildcard,
            HirPatternKind::Binding { local, name } => HirPatternKind::Binding {
                local: *local,
                name: name.clone(),
            },
            HirPatternKind::Int(value) => HirPatternKind::Int(*value),
            HirPatternKind::Bool(value) => HirPatternKind::Bool(*value),
            HirPatternKind::Variant { def, index, args } => {
                let substituted = substitute_deep(&pattern.ty, subst);
                let enum_args = match &substituted {
                    Type::Adt { args, .. } => args.clone(),
                    _ => Vec::new(),
                };
                let new_def = self.ensure_variant(*def, enum_args);
                HirPatternKind::Variant {
                    def: new_def,
                    index: *index,
                    args: args
                        .iter()
                        .map(|arg| self.rewrite_pattern(arg, subst))
                        .collect(),
                }
            }
            HirPatternKind::Tuple(items) => HirPatternKind::Tuple(
                items
                    .iter()
                    .map(|item| self.rewrite_pattern(item, subst))
                    .collect(),
            ),
            HirPatternKind::Error => HirPatternKind::Error,
        };
        HirPattern {
            kind,
            ty,
            span: pattern.span,
        }
    }

    fn instantiate_ref(&mut self, def: DefId, args: Vec<Type>, span: Span) -> DefId {
        let input = self.input;
        let data = &input.defs[def.0 as usize];
        let arity = data.generic_params.len();
        let name = data.name.clone();
        let module = data.module;
        let kind = data.kind;
        let mut args = args;
        if args.len() != arity {
            self.error(
                module,
                "E0707",
                span,
                format!(
                    "`{name}` needs {arity} type argument(s) to be monomorphized, found {}",
                    args.len()
                ),
            );
            args.resize(arity, Type::Error);
            args.truncate(arity);
        }
        match kind {
            DefKind::Variant(_) => self.ensure_variant(def, args),
            _ => self.ensure(def, args),
        }
    }

    fn instantiate_adt_ref(&mut self, def: DefId, args: Vec<Type>, span: Span) -> DefId {
        self.instantiate_ref(def, args, span)
    }

    // -- assembly --------------------------------------------------------------

    fn finish(self) -> MonoOutput {
        let mut modules: Vec<HirModule> = self
            .input
            .modules
            .iter()
            .map(|module| HirModule {
                id: module.id,
                name: module.name.clone(),
                path: module.path.clone(),
                imports: Vec::new(),
                items: Vec::new(),
            })
            .collect();
        let mut items = self.output_items;
        items.sort_by_key(|(def, _, _)| *def);
        for (_, module, item) in items {
            modules[module.0 as usize].items.push(item);
        }
        let program = HirProgram {
            modules,
            defs: self.output_defs,
        };
        let mut diagnostics = self.diagnostics;
        diagnostics.extend(validate_concrete(&program));
        MonoOutput {
            program,
            diagnostics,
        }
    }
}

/// Recursively applies `subst` without remapping nominal types. Used to build
/// instance keys, which live in input space.
fn substitute_deep(ty: &Type, subst: &HashMap<ParamId, Type>) -> Type {
    match ty {
        Type::Param(param) => match subst.get(&param.id) {
            Some(replacement) => substitute_deep(replacement, subst),
            None => ty.clone(),
        },
        Type::Tuple(elems) => Type::Tuple(
            elems
                .iter()
                .map(|elem| substitute_deep(elem, subst))
                .collect(),
        ),
        Type::Fn { params, ret } => Type::Fn {
            params: params
                .iter()
                .map(|param| substitute_deep(param, subst))
                .collect(),
            ret: Box::new(substitute_deep(ret, subst)),
        },
        Type::Ref { mutable, inner } => Type::Ref {
            mutable: *mutable,
            inner: Box::new(substitute_deep(inner, subst)),
        },
        Type::Adt { def, args } => Type::Adt {
            def: *def,
            args: args.iter().map(|arg| substitute_deep(arg, subst)).collect(),
        },
        other => other.clone(),
    }
}

fn item_def(item: &HirItem) -> Option<DefId> {
    match item {
        HirItem::Fn(item) => Some(item.def),
        HirItem::Const(item) => Some(item.def),
        HirItem::Struct(item) => Some(item.def),
        HirItem::Enum(item) => Some(item.def),
        HirItem::TypeAlias(item) => Some(item.def),
        HirItem::Theorem(item) => Some(item.def),
    }
}

/// Checks that item-level types are fully concrete after monomorphization.
///
/// Expression-level types are checked inline while rewriting (unresolved
/// parameters produce `E0708` there); this pass re-checks the signatures that
/// later phases rely on.
pub fn validate_concrete(program: &HirProgram) -> Vec<SemaDiagnostic> {
    let mut diagnostics = Vec::new();
    for module in &program.modules {
        for item in &module.items {
            let mut check = |ty: &Type, span: Span| {
                if ty.has_params() {
                    diagnostics.push(SemaDiagnostic {
                        module: module.id,
                        diag: crate::diag::Diag::error(
                            "E0708",
                            span,
                            "unresolved type parameter after monomorphization",
                        ),
                    });
                }
                if let Type::Adt { args, .. } = ty
                    && !args.is_empty()
                {
                    diagnostics.push(SemaDiagnostic {
                        module: module.id,
                        diag: crate::diag::Diag::error(
                            "E0708",
                            span,
                            "unresolved generic type application after monomorphization",
                        ),
                    });
                }
            };
            match item {
                HirItem::Fn(item) => {
                    for param in &item.params {
                        check(&param.ty, param.span);
                    }
                    for local in &item.locals {
                        check(&local.ty, local.span);
                    }
                    check(&item.ret, item.span);
                }
                HirItem::Const(item) => check(&item.ty, item.span),
                HirItem::Struct(item) => {
                    for field in &item.fields {
                        check(&field.ty, field.span);
                    }
                }
                HirItem::Enum(item) => {
                    for variant in &item.variants {
                        for field in &variant.fields {
                            check(field, variant.span);
                        }
                    }
                }
                HirItem::TypeAlias(item) => check(&item.target, item.span),
                HirItem::Theorem(_) => {}
            }
        }
    }
    diagnostics
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::analyze_one;

    fn mono_with(source: &str, limits: MonoLimits) -> (MonoOutput, Vec<String>) {
        let out = analyze_one(source);
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
        (monomorphize(&out.hir, limits), out.sources)
    }

    fn mono(source: &str) -> MonoOutput {
        mono_with(source, MonoLimits::default()).0
    }

    fn fn_names(output: &MonoOutput) -> Vec<String> {
        output
            .program
            .modules
            .iter()
            .flat_map(|module| module.items.iter())
            .filter_map(|item| match item {
                HirItem::Fn(f) => Some(f.name.clone()),
                _ => None,
            })
            .collect()
    }

    fn def_names(output: &MonoOutput) -> Vec<String> {
        output
            .program
            .defs
            .iter()
            .map(|def| def.name.clone())
            .collect()
    }

    #[test]
    fn non_generic_program_is_preserved() {
        let output = mono("fn main() -> Int { 1 }");
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        assert_eq!(fn_names(&output), vec!["main"]);
    }

    #[test]
    fn generic_function_is_cached_per_type() {
        let output = mono(
            "fn identity<T>(x: T) -> T { x } \
             fn main() -> Int { identity(1) + identity(2) }",
        );
        let names = fn_names(&output);
        assert_eq!(
            names.iter().filter(|name| *name == "identity<Int>").count(),
            1,
            "the same instantiation must be shared: {names:?}"
        );
    }

    #[test]
    fn distinct_type_arguments_produce_distinct_instances() {
        let output = mono(
            "fn identity<T>(x: T) -> T { x } \
             fn main() -> Int { let a = identity(1); let b = identity(true); 0 }",
        );
        let names = fn_names(&output);
        assert!(names.contains(&"identity<Int>".to_string()), "{names:?}");
        assert!(names.contains(&"identity<Bool>".to_string()), "{names:?}");
    }

    #[test]
    fn generic_struct_instances() {
        let output = mono(
            "struct Pair<T, U> { first: T, second: U } fn main() { let p = Pair { first: 1, second: true }; }",
        );
        let names = def_names(&output);
        assert!(
            names.iter().any(|name| name == "Pair<Int, Bool>"),
            "{names:?}"
        );
    }

    #[test]
    fn generic_enum_instances_and_variants() {
        let output = mono(
            "enum Option<T> { Some(T), None } \
             fn get(o: Option<Int>) -> Int { match o { Option::Some(v) => v, Option::None => 0 } } \
             fn main() -> Int { get(Option::Some(3)) }",
        );
        assert!(output.diagnostics.is_empty(), "{:?}", output.diagnostics);
        let names = def_names(&output);
        assert!(names.iter().any(|name| name == "Option<Int>"), "{names:?}");
        assert!(
            names.iter().any(|name| name == "Option<Int>::Some"),
            "{names:?}"
        );
    }

    #[test]
    fn nested_generic_applications() {
        let output = mono(
            "struct Inner<T> { v: T } struct Outer<T> { inner: Inner<T> } \
             fn main() { let o = Outer { inner: Inner { v: 1 } }; }",
        );
        let names = def_names(&output);
        assert!(names.iter().any(|name| name == "Inner<Int>"), "{names:?}");
        assert!(
            names.iter().any(|name| name.starts_with("Outer<")),
            "{names:?}"
        );
    }

    #[test]
    fn recursive_generic_instantiation_terminates() {
        let output = mono("fn count<T>(x: T) -> Int { count(x) } fn main() -> Int { count(1) }");
        let names = fn_names(&output);
        assert_eq!(
            names
                .iter()
                .filter(|name| name.starts_with("count<"))
                .count(),
            1,
            "a recursive call with the same arguments must reuse the instance: {names:?}"
        );
    }

    #[test]
    fn unbounded_expansion_hits_the_limit() {
        let (output, _) = mono_with(
            "struct Wrap<T> { inner: T } \
             fn wrap<T>(v: T) -> Wrap<T> { Wrap { inner: v } } \
             fn odd<T>(x: T) -> Int { even(wrap(x)) } \
             fn even<T>(x: T) -> Int { odd(wrap(x)) } \
             fn main() -> Int { odd(1) }",
            MonoLimits {
                max_depth: 8,
                max_instances: 64,
            },
        );
        assert!(
            output
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.diag.code == "E0706"),
            "expected an expansion-limit diagnostic, got {:?}",
            output.diagnostics
        );
    }

    #[test]
    fn many_non_generic_functions_do_not_hit_the_limit() {
        // The instance limit guards generic expansion, not program size.
        let mut source = String::new();
        for i in 0..600 {
            source.push_str(&format!("fn f{i}(x: Int) -> Int {{ x + {i} }}\n"));
        }
        source.push_str("fn main() -> Int { f0(0) + f599(599) }");
        let output = mono(&source);
        assert!(
            !output
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.diag.code == "E0706"),
            "non-generic functions must not exhaust the generic limit: {:?}",
            output.diagnostics
        );
    }

    #[test]
    fn generic_function_used_as_a_value_is_rejected() {
        let output = mono("fn identity<T>(x: T) -> T { x } fn main() { let f = identity; }");
        assert!(
            output
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.diag.code == "E0707"),
            "{:?}",
            output.diagnostics
        );
    }

    #[test]
    fn monomorphization_is_deterministic() {
        let source = "enum Option<T> { Some(T), None } \
                      fn unwrap_or(o: Option<Int>, fallback: Int) -> Int { \
                          match o { Option::Some(v) => v, Option::None => fallback } } \
                      fn main() -> Int { unwrap_or(Option::Some(1), 2) }";
        let first = mono(source);
        let second = mono(source);
        assert_eq!(first.program.defs.len(), second.program.defs.len());
        for (left, right) in first.program.defs.iter().zip(&second.program.defs) {
            assert_eq!(left.name, right.name);
            assert_eq!(left.kind, right.kind);
            assert_eq!(left.span, right.span);
        }
    }
}
