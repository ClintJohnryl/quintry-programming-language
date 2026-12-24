//! HIR → MIR lowering.
//!
//! Lowering is deliberately total on the HIR produced by semantic analysis:
//! constructs whose runtime representation is not defined yet (references,
//! first-class variant constructors, ...) are rejected with an explicit
//! `E0410` diagnostic instead of being lowered to something meaningless.
//!
//! Contracts (`requires`/`ensures`) are statically type-checked but are not
//! lowered into MIR in M4: runtime contract enforcement belongs to a later
//! milestone.

use std::collections::HashMap;

use crate::ast::{BinaryOp, UnaryOp};
use crate::diag::Span;
use crate::hir::LocalId as HirLocalIdAlias;
use crate::hir::{
    DefKind, HirBlock, HirConst, HirExpr, HirExprKind, HirFn, HirItem, HirMatchArm, HirPattern,
    HirPatternKind, HirProgram, HirStmt,
};
use crate::sema::SemaDiagnostic;

use super::{
    AdtId, AdtInfo, AdtKind, AggregateKind, BasicBlock, BinOp, BlockId, ConstValue, FnId,
    LocalDecl, LocalId, MirFn, MirProgram, MirType, Operand, Place, Projection, Rvalue, Statement,
    StatementKind, Terminator, TerminatorKind, UnOp, VariantInfo,
};

pub struct LowerOutput {
    pub program: MirProgram,
    pub diagnostics: Vec<SemaDiagnostic>,
}

pub fn lower(hir: &HirProgram) -> LowerOutput {
    let mut lowerer = Lowerer {
        hir,
        adts: Vec::new(),
        adt_map: HashMap::new(),
        variant_map: HashMap::new(),
        fn_map: HashMap::new(),
        functions: Vec::new(),
        diagnostics: Vec::new(),
        module: crate::hir::ModuleId(0),
        entry: None,
    };
    lowerer.run();
    LowerOutput {
        program: MirProgram {
            functions: lowerer.functions,
            adts: lowerer.adts,
            entry: lowerer.entry,
        },
        diagnostics: lowerer.diagnostics,
    }
}

struct Lowerer<'a> {
    hir: &'a HirProgram,
    adts: Vec<AdtInfo>,
    /// HIR nominal type → MIR ADT.
    adt_map: HashMap<crate::hir::DefId, AdtId>,
    /// HIR enum variant → (ADT, variant index).
    variant_map: HashMap<crate::hir::DefId, (AdtId, u32)>,
    /// HIR function/const → MIR function.
    fn_map: HashMap<crate::hir::DefId, FnId>,
    functions: Vec<MirFn>,
    diagnostics: Vec<SemaDiagnostic>,
    module: crate::hir::ModuleId,
    entry: Option<FnId>,
}

impl Lowerer<'_> {
    fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics.push(SemaDiagnostic {
            module: self.module,
            diag: crate::diag::Diag::error(code, span, message),
        });
    }

    fn unsupported(&mut self, span: Span, message: impl Into<String>) {
        self.error("E0410", span, message);
    }

    fn file(&self) -> String {
        self.hir.modules[self.module.0 as usize].path.clone()
    }

    fn run(&mut self) {
        let hir = self.hir;

        // Phase 1: assign stable ids for nominal types and functions.
        for (module_index, module) in hir.modules.iter().enumerate() {
            self.module = crate::hir::ModuleId(module_index as u32);
            for item in &module.items {
                match item {
                    HirItem::Struct(decl) => {
                        let id = AdtId(self.adts.len() as u32);
                        self.adt_map.insert(decl.def, id);
                        self.adts.push(AdtInfo {
                            name: decl.name.clone(),
                            kind: AdtKind::Struct,
                            fields: Vec::new(),
                            variants: Vec::new(),
                        });
                    }
                    HirItem::Enum(decl) => {
                        let id = AdtId(self.adts.len() as u32);
                        self.adt_map.insert(decl.def, id);
                        for (index, variant) in decl.variants.iter().enumerate() {
                            self.variant_map.insert(variant.def, (id, index as u32));
                        }
                        self.adts.push(AdtInfo {
                            name: decl.name.clone(),
                            kind: AdtKind::Enum,
                            fields: Vec::new(),
                            variants: Vec::new(),
                        });
                    }
                    HirItem::Fn(decl) => {
                        let id = FnId(self.fn_map.len() as u32);
                        self.fn_map.insert(decl.def, id);
                        if module_index == 0 && decl.name == "main" {
                            self.entry = Some(id);
                        }
                    }
                    HirItem::Const(decl) => {
                        let id = FnId(self.fn_map.len() as u32);
                        self.fn_map.insert(decl.def, id);
                    }
                    HirItem::TypeAlias(_) | HirItem::Theorem(_) => {}
                }
            }
        }

        // Phase 2: fill nominal type metadata now that every id exists.
        for module in &hir.modules {
            for item in &module.items {
                match item {
                    HirItem::Struct(decl) => {
                        let id = self.adt_map[&decl.def];
                        let fields = decl
                            .fields
                            .iter()
                            .map(|field| self.lower_type(&field.ty))
                            .collect();
                        self.adts[id.0 as usize].fields = fields;
                    }
                    HirItem::Enum(decl) => {
                        let id = self.adt_map[&decl.def];
                        let variants = decl
                            .variants
                            .iter()
                            .map(|variant| VariantInfo {
                                name: variant.name.clone(),
                                fields: variant
                                    .fields
                                    .iter()
                                    .map(|ty| self.lower_type(ty))
                                    .collect(),
                            })
                            .collect();
                        self.adts[id.0 as usize].variants = variants;
                    }
                    _ => {}
                }
            }
        }

        // Phase 3: lower bodies, in the same order ids were assigned.
        for (module_index, module) in hir.modules.iter().enumerate() {
            self.module = crate::hir::ModuleId(module_index as u32);
            for item in &module.items {
                match item {
                    HirItem::Fn(decl) => {
                        let id = self.fn_map[&decl.def];
                        let lowered = self.lower_fn(id, decl);
                        self.functions.push(lowered);
                    }
                    HirItem::Const(decl) => {
                        let id = self.fn_map[&decl.def];
                        let lowered = self.lower_const_fn(id, decl);
                        self.functions.push(lowered);
                    }
                    _ => {}
                }
            }
        }
    }

    fn lower_type(&self, ty: &crate::hir::Type) -> MirType {
        use crate::hir::Type;
        match ty {
            Type::Int => MirType::Int,
            Type::Bool => MirType::Bool,
            Type::Unit => MirType::Unit,
            Type::Never => MirType::Never,
            Type::Text => MirType::Text,
            Type::Tuple(elems) => {
                MirType::Tuple(elems.iter().map(|elem| self.lower_type(elem)).collect())
            }
            Type::Fn { params, ret } => MirType::Fn {
                params: params.iter().map(|param| self.lower_type(param)).collect(),
                ret: Box::new(self.lower_type(ret)),
            },
            Type::Ref { mutable, inner } => MirType::Ref {
                mutable: *mutable,
                inner: Box::new(self.lower_type(inner)),
            },
            Type::Adt { def, .. } => match self.adt_map.get(def) {
                Some(adt) => MirType::Adt(*adt),
                None => MirType::Error,
            },
            // Monomorphization must have removed every parameter before MIR;
            // reaching one here means an earlier error was already reported.
            Type::Param(_) => MirType::Error,
            Type::Error => MirType::Error,
        }
    }

    // -- functions ----------------------------------------------------------

    fn lower_fn(&mut self, _id: FnId, decl: &HirFn) -> MirFn {
        let ret_ty = self.lower_type(&decl.ret);
        let file = self.file();
        let mut builder = FnBuilder::new();
        // Local 0 is the return place.
        let return_local = builder.push_local("", ret_ty.clone(), false, decl.span);
        for param in &decl.params {
            let ty = self.lower_type(&param.ty);
            let local = builder.push_local(&param.name, ty, false, param.span);
            builder.params.push(local);
            builder.local_map.insert(param.local, local);
        }
        self.lower_block_into(&mut builder, &decl.body, return_local);
        self.finish_fn(&mut builder, decl.span);
        MirFn {
            name: decl.name.clone(),
            file,
            params: builder.params,
            locals: builder.locals,
            blocks: builder.blocks,
            ret_ty,
            span: decl.span,
        }
    }

    fn lower_const_fn(&mut self, _id: FnId, decl: &HirConst) -> MirFn {
        let ret_ty = self.lower_type(&decl.ty);
        let file = self.file();
        let mut builder = FnBuilder::new();
        let return_local = builder.push_local("", ret_ty.clone(), false, decl.span);
        self.lower_into(&mut builder, &decl.value, return_local);
        self.finish_fn(&mut builder, decl.span);
        MirFn {
            name: format!("const {}", decl.name),
            file,
            params: builder.params,
            locals: builder.locals,
            blocks: builder.blocks,
            ret_ty,
            span: decl.span,
        }
    }

    fn finish_fn(&mut self, builder: &mut FnBuilder, decl_span: Span) {
        if !builder.current_terminated() {
            if builder.unreachable {
                builder.terminate(TerminatorKind::Unreachable, decl_span);
            } else if builder.locals[0].ty == MirType::Unit {
                builder.terminate(TerminatorKind::Return(None), decl_span);
            } else {
                builder.terminate(
                    TerminatorKind::Return(Some(Operand::Move(Place::local(LocalId(0))))),
                    decl_span,
                );
            }
        }
        builder.fill_unterminated(decl_span);
    }

    // -- blocks ----------------------------------------------------------------

    fn lower_block_into(&mut self, builder: &mut FnBuilder, block: &HirBlock, dest: LocalId) {
        for stmt in &block.stmts {
            if builder.unreachable {
                break;
            }
            match stmt {
                HirStmt::Let(stmt) => {
                    let ty = self.lower_type(&stmt.ty);
                    let local = builder.push_local(&stmt.name, ty, stmt.mutable, stmt.span);
                    builder.local_map.insert(stmt.local, local);
                    self.lower_into(builder, &stmt.init, local);
                }
                HirStmt::Print(stmt) => {
                    let operand = self.lower_read_operand(builder, &stmt.value);
                    builder.print(operand, stmt.newline, stmt.span);
                }
                HirStmt::Expr(expr) => {
                    self.lower_expr(builder, expr);
                }
                HirStmt::Assign(stmt) => {
                    let value = self.lower_expr(builder, &stmt.value);
                    let operand = read_operand(&self.adts, builder, value);
                    let place = self.lower_assign_place(builder, &stmt.place);
                    builder.assign(place, Rvalue::Use(operand), stmt.span);
                }
            }
        }
        if builder.unreachable {
            return;
        }
        match &block.tail {
            Some(tail) => self.lower_into(builder, tail, dest),
            None => {
                if builder.locals[dest.0 as usize].ty == MirType::Unit {
                    self.assign_const(builder, dest, ConstValue::Unit, block.span);
                }
            }
        }
    }

    // -- expressions -------------------------------------------------------------

    fn lower_expr(&mut self, builder: &mut FnBuilder, expr: &HirExpr) -> LocalId {
        let ty = self.lower_type(&expr.ty);
        let local = builder.push_local("", ty, false, expr.span);
        self.lower_into(builder, expr, local);
        local
    }

    fn lower_into(&mut self, builder: &mut FnBuilder, expr: &HirExpr, dest: LocalId) {
        if builder.unreachable {
            return;
        }
        match &expr.kind {
            HirExprKind::Int(value) => {
                self.assign_const(builder, dest, ConstValue::Int(*value), expr.span);
            }
            HirExprKind::Bool(value) => {
                self.assign_const(builder, dest, ConstValue::Bool(*value), expr.span);
            }
            HirExprKind::Str(value) => {
                self.assign_const(builder, dest, ConstValue::Text(value.clone()), expr.span);
            }
            HirExprKind::Input => {
                builder.assign(Place::local(dest), Rvalue::Input, expr.span);
            }
            HirExprKind::ToText(inner) => {
                let operand = self.lower_read_operand(builder, inner);
                builder.assign(Place::local(dest), Rvalue::ToText(operand), expr.span);
            }
            HirExprKind::Local(local) => {
                let Some(source) = builder.local_map.get(local).copied() else {
                    return;
                };
                let operand = read_operand(&self.adts, builder, source);
                builder.assign(Place::local(dest), Rvalue::Use(operand), expr.span);
            }
            HirExprKind::Item { def, .. } => self.lower_item_value(builder, *def, dest, expr.span),
            HirExprKind::Tuple(elems) => {
                if elems.is_empty() {
                    self.assign_const(builder, dest, ConstValue::Unit, expr.span);
                    return;
                }
                let operands = self.lower_operands(builder, elems);
                builder.assign(
                    Place::local(dest),
                    Rvalue::Aggregate(AggregateKind::Tuple, operands),
                    expr.span,
                );
            }
            HirExprKind::Struct { def, fields } => {
                let Some(adt) = self.adt_map.get(def).copied() else {
                    return;
                };
                let mut sorted: Vec<&crate::hir::HirFieldInit> = fields.iter().collect();
                sorted.sort_by_key(|field| field.index);
                let mut operands = Vec::new();
                for field in sorted {
                    let local = self.lower_expr(builder, &field.value);
                    operands.push(Operand::Move(Place::local(local)));
                }
                builder.assign(
                    Place::local(dest),
                    Rvalue::Aggregate(AggregateKind::Struct { adt }, operands),
                    expr.span,
                );
            }
            HirExprKind::Field { base, index, .. } => {
                // Project the base place directly when possible: moving the
                // whole aggregate just to read one field would destroy
                // partial-move semantics.
                let ty = self.lower_type(&expr.ty);
                let place = match self.lower_place_expr(builder, base) {
                    Some(mut place) => {
                        place.projection.push(Projection::Field(*index));
                        place
                    }
                    None => {
                        let base_local = self.lower_expr(builder, base);
                        Place {
                            local: base_local,
                            projection: vec![Projection::Field(*index)],
                        }
                    }
                };
                let operand = place_operand(&self.adts, &place, &ty);
                builder.assign(Place::local(dest), Rvalue::Use(operand), expr.span);
            }
            HirExprKind::Call { callee, args, .. } => {
                // A variant constructor called directly becomes an aggregate.
                if let HirExprKind::Item { def, .. } = &callee.kind
                    && let DefKind::Variant(_) = self.hir.defs[def.0 as usize].kind
                    && let Some((adt, variant)) = self.variant_map.get(def).copied()
                {
                    let payload = self.adts[adt.0 as usize].variants[variant as usize]
                        .fields
                        .len();
                    if payload != args.len() {
                        self.error(
                            "E0401",
                            expr.span,
                            format!(
                                "variant constructor expects {payload} argument(s), got {}",
                                args.len()
                            ),
                        );
                    }
                    let operands = self.lower_operands(builder, args);
                    builder.assign(
                        Place::local(dest),
                        Rvalue::Aggregate(AggregateKind::Enum { adt, variant }, operands),
                        expr.span,
                    );
                    return;
                }
                // Direct function references stay direct operands: this keeps
                // the call target explicit for analysis (and saves a local).
                let callee_operand = match &callee.kind {
                    HirExprKind::Item { def, .. }
                        if matches!(self.hir.defs[def.0 as usize].kind, DefKind::Fn) =>
                    {
                        Operand::Const(ConstValue::Fn(self.fn_map[def]))
                    }
                    _ => {
                        let callee_local = self.lower_expr(builder, callee);
                        Operand::Move(Place::local(callee_local))
                    }
                };
                let args = self.lower_operands(builder, args);
                builder.assign(
                    Place::local(dest),
                    Rvalue::Call {
                        callee: callee_operand,
                        args,
                    },
                    expr.span,
                );
            }
            HirExprKind::Block(block) => self.lower_block_into(builder, block, dest),
            HirExprKind::If {
                cond,
                then_block,
                else_branch,
            } => self.lower_if(
                builder,
                dest,
                cond,
                then_block,
                else_branch.as_deref(),
                expr.span,
            ),
            HirExprKind::While { cond, body } => {
                self.lower_while(builder, dest, cond, body, expr.span)
            }
            HirExprKind::For {
                local,
                start,
                end,
                inclusive,
                body,
                ..
            } => self.lower_for(
                builder, dest, *local, start, end, *inclusive, body, expr.span,
            ),
            HirExprKind::Match { scrutinee, arms } => {
                self.lower_match(builder, dest, scrutinee, arms, expr.span)
            }
            HirExprKind::Return(value) => {
                let operand = match value {
                    Some(value) => {
                        let local = self.lower_expr(builder, value);
                        Some(Operand::Move(Place::local(local)))
                    }
                    None => None,
                };
                builder.terminate(TerminatorKind::Return(operand), expr.span);
                builder.start_dead_block();
            }
            HirExprKind::Break => {
                match builder.loops.last().copied() {
                    Some(targets) => {
                        builder.terminate(TerminatorKind::Goto(targets.break_to), expr.span)
                    }
                    // `break` outside a loop was already a type error.
                    None => builder.terminate(TerminatorKind::Unreachable, expr.span),
                }
                builder.start_dead_block();
            }
            HirExprKind::Continue => {
                match builder.loops.last().copied() {
                    Some(targets) => {
                        builder.terminate(TerminatorKind::Goto(targets.continue_to), expr.span)
                    }
                    None => builder.terminate(TerminatorKind::Unreachable, expr.span),
                }
                builder.start_dead_block();
            }
            HirExprKind::Unary { op, operand } => match op {
                UnaryOp::Neg | UnaryOp::Not => {
                    let operand = self.lower_expr(builder, operand);
                    builder.assign(
                        Place::local(dest),
                        Rvalue::Unary(
                            if *op == UnaryOp::Neg {
                                UnOp::Neg
                            } else {
                                UnOp::Not
                            },
                            Operand::Move(Place::local(operand)),
                        ),
                        expr.span,
                    );
                }
                UnaryOp::Ref | UnaryOp::RefMut => {
                    let mutable = *op == UnaryOp::RefMut;
                    let place = match self.lower_place_expr(builder, operand) {
                        Some(place) => place,
                        None => {
                            // Borrowing a temporary: give it storage first.
                            let local = self.lower_expr(builder, operand);
                            Place::local(local)
                        }
                    };
                    builder.assign(
                        Place::local(dest),
                        Rvalue::Ref { mutable, place },
                        expr.span,
                    );
                }
                UnaryOp::Deref => {
                    let ty = self.lower_type(&expr.ty);
                    let place = match self.lower_place_expr(builder, operand) {
                        Some(mut place) => {
                            place.projection.push(Projection::Deref);
                            place
                        }
                        None => {
                            // Dereferencing a non-place reference value.
                            let local = self.lower_expr(builder, operand);
                            Place {
                                local,
                                projection: vec![Projection::Deref],
                            }
                        }
                    };
                    let operand = place_operand(&self.adts, &place, &ty);
                    builder.assign(Place::local(dest), Rvalue::Use(operand), expr.span);
                }
            },
            HirExprKind::Binary { op, lhs, rhs } => {
                // Comparisons and Text concatenation only read their operands;
                // `Text` is not `Copy`, so evaluating it as a value would move
                // it. Concatenation always allocates a new buffer, so there is
                // nothing to gain from consuming the inputs.
                let reads_operands =
                    matches!(op, crate::ast::BinaryOp::Eq | crate::ast::BinaryOp::Ne)
                        || (matches!(op, crate::ast::BinaryOp::Add)
                            && (lhs.ty == crate::hir::Type::Text
                                || rhs.ty == crate::hir::Type::Text));
                let (left, right) = if reads_operands {
                    (
                        self.lower_read_operand(builder, lhs),
                        self.lower_read_operand(builder, rhs),
                    )
                } else {
                    let lhs = self.lower_expr(builder, lhs);
                    let rhs = self.lower_expr(builder, rhs);
                    (
                        Operand::Move(Place::local(lhs)),
                        Operand::Move(Place::local(rhs)),
                    )
                };
                builder.assign(
                    Place::local(dest),
                    Rvalue::Binary(bin_op(*op), left, right),
                    expr.span,
                );
            }
            // `match` was already rejected by semantic analysis (E0310).
            HirExprKind::Error => {}
        }
    }

    fn lower_item_value(
        &mut self,
        builder: &mut FnBuilder,
        def: crate::hir::DefId,
        dest: LocalId,
        span: Span,
    ) {
        let kind = self.hir.defs[def.0 as usize].kind;
        match kind {
            DefKind::Fn => {
                let id = self.fn_map[&def];
                builder.assign(
                    Place::local(dest),
                    Rvalue::Use(Operand::Const(ConstValue::Fn(id))),
                    span,
                );
            }
            DefKind::Const => {
                let id = self.fn_map[&def];
                builder.assign(
                    Place::local(dest),
                    Rvalue::Call {
                        callee: Operand::Const(ConstValue::Fn(id)),
                        args: Vec::new(),
                    },
                    span,
                );
            }
            DefKind::Variant(_) => {
                let Some((adt, variant)) = self.variant_map.get(&def).copied() else {
                    return;
                };
                let fields = self.adts[adt.0 as usize].variants[variant as usize]
                    .fields
                    .len();
                if fields == 0 {
                    builder.assign(
                        Place::local(dest),
                        Rvalue::Aggregate(AggregateKind::Enum { adt, variant }, Vec::new()),
                        span,
                    );
                } else {
                    self.unsupported(
                        span,
                        "using a variant constructor as a value is not supported yet; call it directly",
                    );
                }
            }
            DefKind::Struct | DefKind::Enum | DefKind::TypeAlias | DefKind::Theorem => {
                // Already a type error in semantic analysis; nothing to lower.
            }
        }
    }

    fn lower_operands(&mut self, builder: &mut FnBuilder, exprs: &[HirExpr]) -> Vec<Operand> {
        exprs
            .iter()
            .map(|expr| {
                let local = self.lower_expr(builder, expr);
                Operand::Move(Place::local(local))
            })
            .collect()
    }

    fn lower_if(
        &mut self,
        builder: &mut FnBuilder,
        dest: LocalId,
        cond: &HirExpr,
        then_block: &HirBlock,
        else_branch: Option<&HirExpr>,
        span: Span,
    ) {
        let cond_local = self.lower_expr(builder, cond);
        let then_bb = builder.new_block();
        let else_bb = builder.new_block();
        let join_bb = builder.new_block();
        builder.terminate(
            TerminatorKind::Branch {
                cond: Operand::Move(Place::local(cond_local)),
                then_block: then_bb,
                else_block: else_bb,
            },
            span,
        );

        builder.switch_to(then_bb);
        builder.unreachable = false;
        self.lower_block_into(builder, then_block, dest);
        let then_unreachable = builder.unreachable;
        if !builder.unreachable {
            builder.terminate(TerminatorKind::Goto(join_bb), then_block.span);
        }

        builder.switch_to(else_bb);
        builder.unreachable = false;
        let else_unreachable = match else_branch {
            Some(branch) => {
                self.lower_into(builder, branch, dest);
                builder.unreachable
            }
            None => {
                self.assign_const(builder, dest, ConstValue::Unit, span);
                false
            }
        };
        if !builder.unreachable {
            builder.terminate(TerminatorKind::Goto(join_bb), span);
        }

        builder.switch_to(join_bb);
        builder.unreachable = then_unreachable && else_unreachable;
    }

    fn lower_while(
        &mut self,
        builder: &mut FnBuilder,
        dest: LocalId,
        cond: &HirExpr,
        body: &HirBlock,
        span: Span,
    ) {
        let head = builder.new_block();
        let body_bb = builder.new_block();
        let exit = builder.new_block();

        builder.terminate(TerminatorKind::Goto(head), span);
        builder.switch_to(head);
        builder.unreachable = false;
        let cond_local = self.lower_expr(builder, cond);
        builder.terminate(
            TerminatorKind::Branch {
                cond: Operand::Move(Place::local(cond_local)),
                then_block: body_bb,
                else_block: exit,
            },
            cond.span,
        );

        builder.switch_to(body_bb);
        builder.unreachable = false;
        builder.loops.push(LoopTargets {
            break_to: exit,
            continue_to: head,
        });
        let unit = builder.push_local("", MirType::Unit, false, body.span);
        self.lower_block_into(builder, body, unit);
        builder.loops.pop();
        if !builder.unreachable {
            builder.terminate(TerminatorKind::Goto(head), body.span);
        }

        builder.switch_to(exit);
        builder.unreachable = false;
        if builder.locals[dest.0 as usize].ty == MirType::Unit {
            self.assign_const(builder, dest, ConstValue::Unit, span);
        }
    }

    /// Lowers `for i in start..end { body }` to an explicit CFG. The end bound
    /// is evaluated once before the loop; `continue` jumps to the increment
    /// (not the header), so it cannot skip it; `break` jumps to the exit.
    #[allow(clippy::too_many_arguments)]
    fn lower_for(
        &mut self,
        builder: &mut FnBuilder,
        dest: LocalId,
        binding: HirLocalIdAlias,
        start: &HirExpr,
        end: &HirExpr,
        inclusive: bool,
        body: &HirBlock,
        span: Span,
    ) {
        let counter = builder.push_local("#counter", MirType::Int, true, span);
        self.lower_into(builder, start, counter);
        let end_local = builder.push_local("#end", MirType::Int, false, span);
        self.lower_into(builder, end, end_local);
        // The body's `i` reads the counter; the increment is compiler-internal.
        builder.local_map.insert(binding, counter);

        let head = builder.new_block();
        let body_bb = builder.new_block();
        let step = builder.new_block();
        let exit = builder.new_block();

        builder.terminate(TerminatorKind::Goto(head), span);
        builder.switch_to(head);
        builder.unreachable = false;
        let cond = builder.push_local("", MirType::Bool, false, span);
        builder.assign(
            Place::local(cond),
            Rvalue::Binary(
                if inclusive { BinOp::Le } else { BinOp::Lt },
                Operand::Copy(Place::local(counter)),
                Operand::Copy(Place::local(end_local)),
            ),
            span,
        );
        builder.terminate(
            TerminatorKind::Branch {
                cond: Operand::Move(Place::local(cond)),
                then_block: body_bb,
                else_block: exit,
            },
            span,
        );

        builder.switch_to(body_bb);
        builder.unreachable = false;
        builder.loops.push(LoopTargets {
            break_to: exit,
            continue_to: step,
        });
        let unit = builder.push_local("", MirType::Unit, false, body.span);
        self.lower_block_into(builder, body, unit);
        builder.loops.pop();
        if !builder.unreachable {
            builder.terminate(TerminatorKind::Goto(step), body.span);
        }

        builder.switch_to(step);
        builder.unreachable = false;
        if inclusive {
            // `counter <= end` allows the last iteration at `Int::MAX`;
            // incrementing there would overflow, so exit instead.
            let done = builder.push_local("", MirType::Bool, false, span);
            builder.assign(
                Place::local(done),
                Rvalue::Binary(
                    BinOp::Eq,
                    Operand::Copy(Place::local(counter)),
                    Operand::Copy(Place::local(end_local)),
                ),
                span,
            );
            let increment = builder.new_block();
            builder.terminate(
                TerminatorKind::Branch {
                    cond: Operand::Move(Place::local(done)),
                    then_block: exit,
                    else_block: increment,
                },
                span,
            );
            builder.switch_to(increment);
            builder.unreachable = false;
        }
        builder.assign(
            Place::local(counter),
            Rvalue::Binary(
                BinOp::Add,
                Operand::Copy(Place::local(counter)),
                Operand::Const(ConstValue::Int(1)),
            ),
            span,
        );
        builder.terminate(TerminatorKind::Goto(head), span);

        builder.switch_to(exit);
        builder.unreachable = false;
        if builder.locals[dest.0 as usize].ty == MirType::Unit {
            self.assign_const(builder, dest, ConstValue::Unit, span);
        }
    }

    /// Maps a resolved HIR place to a MIR place.
    /// Lowers a place expression (a local or a field chain) to a MIR place.
    /// Lowers an expression for a read-only use (`print`, `==`). A place is
    /// read without being moved; a temporary is lowered normally.
    fn lower_read_operand(&mut self, builder: &mut FnBuilder, expr: &HirExpr) -> Operand {
        if let Some(place) = self.lower_place_expr(builder, expr) {
            // `Copy` is the read convention here: every ownership pass treats
            // it as a non-consuming use, even for non-`Copy` types like `Text`.
            return Operand::Copy(place);
        }
        let local = self.lower_expr(builder, expr);
        read_operand(&self.adts, builder, local)
    }

    fn lower_place_expr(&self, builder: &FnBuilder, expr: &HirExpr) -> Option<Place> {
        match &expr.kind {
            HirExprKind::Local(local) => {
                let mir_local = builder.local_map.get(local).copied()?;
                Some(Place::local(mir_local))
            }
            HirExprKind::Field { base, index, .. } => {
                let mut place = self.lower_place_expr(builder, base)?;
                place.projection.push(Projection::Field(*index));
                Some(place)
            }
            HirExprKind::Unary {
                op: UnaryOp::Deref,
                operand,
            } => {
                let mut place = self.lower_place_expr(builder, operand)?;
                place.projection.push(Projection::Deref);
                Some(place)
            }
            _ => None,
        }
    }

    fn lower_assign_place(&mut self, builder: &FnBuilder, place: &crate::hir::HirPlace) -> Place {
        let local = match builder.local_map.get(&place.local).copied() {
            Some(local) => local,
            None => {
                self.diagnostics.push(SemaDiagnostic {
                    module: self.module,
                    diag: crate::diag::Diag::error(
                        "E0403",
                        place.span,
                        "internal: assignment place has no MIR local",
                    ),
                });
                LocalId(0)
            }
        };
        let mut projection = Vec::new();
        for item in &place.projection {
            match item {
                crate::hir::HirProjection::Field(index) => {
                    projection.push(Projection::Field(*index));
                }
                crate::hir::HirProjection::Deref { .. } => {
                    projection.push(Projection::Deref);
                }
            }
        }
        Place { local, projection }
    }

    fn lower_match(
        &mut self,
        builder: &mut FnBuilder,
        dest: LocalId,
        scrutinee: &HirExpr,
        arms: &[HirMatchArm],
        span: Span,
    ) {
        let scrutinee_local = self.lower_expr(builder, scrutinee);
        let join = builder.new_block();

        for arm in arms {
            let arm_block = builder.new_block();
            let next_arm = builder.new_block();
            self.test_pattern(
                builder,
                &arm.pattern,
                Place::local(scrutinee_local),
                arm_block,
                next_arm,
            );
            builder.switch_to(arm_block);
            builder.unreachable = false;
            self.lower_into(builder, &arm.body, dest);
            if !builder.unreachable {
                builder.terminate(TerminatorKind::Goto(join), arm.span);
            }
            builder.switch_to(next_arm);
            builder.unreachable = false;
        }

        // Exhaustiveness was checked, so this fallback is unreachable at
        // runtime; `Trap` keeps the CFG total without pretending it cannot be
        // entered structurally.
        builder.terminate(TerminatorKind::Trap, span);
        builder.switch_to(join);
        builder.unreachable = false;
    }

    fn push_temp(&self, builder: &mut FnBuilder, ty: MirType, span: Span) -> LocalId {
        builder.push_local("", ty, false, span)
    }

    /// Lowers one pattern's tests in the current block: on success control
    /// jumps to `success`, on failure to `fail`.
    fn test_pattern(
        &mut self,
        builder: &mut FnBuilder,
        pattern: &HirPattern,
        place: Place,
        success: BlockId,
        fail: BlockId,
    ) {
        match &pattern.kind {
            HirPatternKind::Wildcard | HirPatternKind::Error => {
                builder.terminate(TerminatorKind::Goto(success), pattern.span);
            }
            HirPatternKind::Binding { local, name } => {
                let ty = self.lower_type(&pattern.ty);
                let mir_local = builder.push_local(name, ty.clone(), false, pattern.span);
                builder.local_map.insert(*local, mir_local);
                let operand = place_operand(&self.adts, &place, &ty);
                builder.assign(Place::local(mir_local), Rvalue::Use(operand), pattern.span);
                builder.terminate(TerminatorKind::Goto(success), pattern.span);
            }
            HirPatternKind::Int(value) => {
                self.test_condition(
                    builder,
                    place,
                    self.lower_type(&pattern.ty),
                    ConstValue::Int(*value),
                    pattern.span,
                    (success, fail),
                );
            }
            HirPatternKind::Bool(value) => {
                self.test_condition(
                    builder,
                    place,
                    self.lower_type(&pattern.ty),
                    ConstValue::Bool(*value),
                    pattern.span,
                    (success, fail),
                );
            }
            HirPatternKind::Variant { index, args, .. } => {
                let tag = self.push_temp(builder, MirType::Int, pattern.span);
                builder.assign(
                    Place::local(tag),
                    Rvalue::Discriminant(place.clone()),
                    pattern.span,
                );
                let payload_block = builder.new_block();
                self.test_condition(
                    builder,
                    Place::local(tag),
                    MirType::Int,
                    ConstValue::Int(i64::from(*index)),
                    pattern.span,
                    (payload_block, fail),
                );
                builder.switch_to(payload_block);
                builder.unreachable = false;
                let entries: Vec<(&HirPattern, Place)> = args
                    .iter()
                    .enumerate()
                    .map(|(field, arg)| {
                        let mut projected = place.clone();
                        projected.projection.push(Projection::Downcast(*index));
                        projected.projection.push(Projection::Field(field as u32));
                        (arg, projected)
                    })
                    .collect();
                self.test_patterns(builder, &entries, success, fail, pattern.span);
            }
            HirPatternKind::Tuple(items) => {
                let entries: Vec<(&HirPattern, Place)> = items
                    .iter()
                    .enumerate()
                    .map(|(field, item)| {
                        let mut projected = place.clone();
                        projected.projection.push(Projection::Field(field as u32));
                        (item, projected)
                    })
                    .collect();
                self.test_patterns(builder, &entries, success, fail, pattern.span);
            }
        }
    }

    fn test_patterns(
        &mut self,
        builder: &mut FnBuilder,
        patterns: &[(&HirPattern, Place)],
        success: BlockId,
        fail: BlockId,
        span: Span,
    ) {
        match patterns.split_first() {
            None => builder.terminate(TerminatorKind::Goto(success), span),
            Some(((pattern, place), rest)) => {
                let rest_block = builder.new_block();
                self.test_pattern(builder, pattern, place.clone(), rest_block, fail);
                builder.switch_to(rest_block);
                builder.unreachable = false;
                self.test_patterns(builder, rest, success, fail, span);
            }
        }
    }

    fn test_condition(
        &mut self,
        builder: &mut FnBuilder,
        place: Place,
        ty: MirType,
        constant: ConstValue,
        span: Span,
        targets: (BlockId, BlockId),
    ) {
        let (success, fail) = targets;
        let left = place_operand(&self.adts, &place, &ty);
        let right = Operand::Const(constant);
        let cond = self.push_temp(builder, MirType::Bool, span);
        builder.assign(
            Place::local(cond),
            Rvalue::Binary(BinOp::Eq, left, right),
            span,
        );
        builder.terminate(
            TerminatorKind::Branch {
                cond: Operand::Move(Place::local(cond)),
                then_block: success,
                else_block: fail,
            },
            span,
        );
    }

    fn assign_const(&self, builder: &mut FnBuilder, dest: LocalId, value: ConstValue, span: Span) {
        builder.assign(Place::local(dest), Rvalue::Use(Operand::Const(value)), span);
    }
}

/// Reads a local as an operand, using `Copy` for `Copy` types and `Move`
/// otherwise (see `mir::ownership::is_copy`).
fn read_operand(adts: &[AdtInfo], builder: &FnBuilder, local: LocalId) -> Operand {
    let ty = &builder.locals[local.0 as usize].ty;
    place_operand(adts, &Place::local(local), ty)
}

fn place_operand(adts: &[AdtInfo], place: &Place, ty: &MirType) -> Operand {
    if crate::mir::ownership::is_copy(adts, ty) {
        Operand::Copy(place.clone())
    } else {
        Operand::Move(place.clone())
    }
}

fn bin_op(op: BinaryOp) -> BinOp {
    match op {
        BinaryOp::Add => BinOp::Add,
        BinaryOp::Sub => BinOp::Sub,
        BinaryOp::Mul => BinOp::Mul,
        BinaryOp::Div => BinOp::Div,
        BinaryOp::Rem => BinOp::Rem,
        BinaryOp::Eq => BinOp::Eq,
        BinaryOp::Ne => BinOp::Ne,
        BinaryOp::Lt => BinOp::Lt,
        BinaryOp::Le => BinOp::Le,
        BinaryOp::Gt => BinOp::Gt,
        BinaryOp::Ge => BinOp::Ge,
        BinaryOp::And => BinOp::And,
        BinaryOp::Or => BinOp::Or,
    }
}

#[derive(Clone, Copy)]
struct LoopTargets {
    break_to: BlockId,
    continue_to: BlockId,
}

struct FnBuilder {
    locals: Vec<LocalDecl>,
    blocks: Vec<BasicBlock>,
    terminated: Vec<bool>,
    current: BlockId,
    params: Vec<LocalId>,
    local_map: HashMap<HirLocalIdAlias, LocalId>,
    loops: Vec<LoopTargets>,
    unreachable: bool,
}

impl FnBuilder {
    fn new() -> Self {
        FnBuilder {
            locals: Vec::new(),
            blocks: vec![BasicBlock {
                statements: Vec::new(),
                terminator: Terminator {
                    kind: TerminatorKind::Unreachable,
                    span: Span::default(),
                },
                span: Span::default(),
            }],
            terminated: vec![false],
            current: BlockId(0),
            params: Vec::new(),
            local_map: HashMap::new(),
            loops: Vec::new(),
            unreachable: false,
        }
    }

    fn push_local(&mut self, name: &str, ty: MirType, mutable: bool, span: Span) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(LocalDecl {
            name: name.to_string(),
            ty,
            mutable,
            span,
        });
        id
    }

    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len() as u32);
        self.blocks.push(BasicBlock {
            statements: Vec::new(),
            terminator: Terminator {
                kind: TerminatorKind::Unreachable,
                span: Span::default(),
            },
            span: Span::default(),
        });
        self.terminated.push(false);
        id
    }

    fn switch_to(&mut self, block: BlockId) {
        self.current = block;
    }

    fn current_terminated(&self) -> bool {
        self.terminated[self.current.0 as usize]
    }

    /// Starts a fresh block after a divergence; code lowered into it is dead
    /// but still well-formed MIR.
    fn start_dead_block(&mut self) {
        let block = self.new_block();
        self.switch_to(block);
        self.unreachable = true;
    }

    fn terminate(&mut self, kind: TerminatorKind, span: Span) {
        let index = self.current.0 as usize;
        debug_assert!(!self.terminated[index], "block terminated twice");
        self.blocks[index].terminator = Terminator { kind, span };
        self.terminated[index] = true;
    }

    fn assign(&mut self, place: Place, rvalue: Rvalue, span: Span) {
        let index = self.current.0 as usize;
        debug_assert!(!self.terminated[index], "statement after terminator");
        self.blocks[index].statements.push(Statement {
            kind: StatementKind::Assign(place, rvalue),
            span,
        });
    }

    fn print(&mut self, value: Operand, newline: bool, span: Span) {
        let index = self.current.0 as usize;
        debug_assert!(!self.terminated[index], "statement after terminator");
        self.blocks[index].statements.push(Statement {
            kind: StatementKind::Print { value, newline },
            span,
        });
    }

    /// Terminates every block that was abandoned (e.g. dead blocks created
    /// after a `return`) so the CFG is complete.
    fn fill_unterminated(&mut self, span: Span) {
        for (index, terminated) in self.terminated.iter_mut().enumerate() {
            if !*terminated {
                self.blocks[index].terminator = Terminator {
                    kind: TerminatorKind::Unreachable,
                    span,
                };
                *terminated = true;
            }
        }
    }
}
