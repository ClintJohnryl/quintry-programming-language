//! Contract verification (R4).
//!
//! Contracts are host-language `Bool` expressions on `requires` (assumed at
//! entry) and `ensures` (one obligation each). Verification happens in QPT:
//!
//! 1. Each expression is abstracted into a [`qpt::Prop`]: Boolean structure is
//!    kept (`&&`, `||`, `!`, `true`, `false`), every other predicate becomes an
//!    opaque atom keyed by its canonical text. Two atom occurrences share a
//!    key only when they are textually identical **and** every local they
//!    mention is provably unchanged by the body; otherwise the key is tagged
//!    `pre:`/`post:`. This is what keeps `requires x > 0` from unsoundly
//!    proving `ensures x > 0` when the body mutates `x`.
//! 2. An untrusted deterministic prover searches for a kernel proof term.
//! 3. [`qpt::verify`] - the sole authority - decides the status.
//! 4. If no proof of the goal exists, a proof of its negation is attempted:
//!    a kernel-accepted refutation makes the obligation `INVALID`.
//!
//! `VERIFIED` means QPT accepted a proof. `INVALID` means QPT accepted a
//! refutation of the goal (or rejected a proposed proof). `UNPROVEN` means
//! neither was found - never "assumed true".
//!
//! The prover never invents rules: it only composes kernel constructors, and
//! every returned term is checked by the kernel before it is recorded.

use std::collections::{HashMap, HashSet};

use qpt::{KernelError, Limits, Prop, Term, VerificationStatus};

use crate::ast::{BinaryOp, UnaryOp};
use crate::diag::Span;
use crate::hir::{DefId, HirBlock, HirExpr, HirExprKind, HirFn, HirStmt, LocalId, Type};
use crate::sema::resolve::{DefData, Resolution};

/// Which contract clause an obligation comes from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ContractKind {
    Requires,
    Ensures,
}

impl ContractKind {
    pub fn as_str(self) -> &'static str {
        match self {
            ContractKind::Requires => "requires",
            ContractKind::Ensures => "ensures",
        }
    }
}

/// One verification obligation derived from a function contract.
#[derive(Clone, Debug)]
pub struct ContractObligation {
    pub function: String,
    pub module: crate::hir::ModuleId,
    pub kind: ContractKind,
    /// 0-based index among the clauses of that kind.
    pub index: usize,
    pub span: Span,
    /// Canonical text of the clause.
    pub expression: String,
    /// Canonical text of every assumed precondition.
    pub assumptions: Vec<String>,
    /// The QPT context the obligation was checked in.
    pub context: qpt::Context,
    /// The QPT proposition of the clause.
    pub goal: Prop,
    pub status: VerificationStatus,
    /// Kernel error, when QPT rejected something.
    pub kernel_error: Option<KernelError>,
    /// The kernel-accepted term (goal proof or refutation).
    pub proof: Option<Term>,
    /// True when `proof` establishes `¬goal` rather than `goal`.
    pub refuted: bool,
    /// QPT proved `⊥` from the preconditions: the outcome is vacuous.
    pub vacuous: bool,
    /// A valuation where the preconditions hold but the goal fails; purely
    /// explanatory, it never decides a status.
    pub countermodel: Option<String>,
    /// Set for call-site obligations (a callee precondition at a call).
    pub call_site: Option<CallSiteInfo>,
}

/// Provenance of a call-site precondition obligation.
#[derive(Clone, Debug)]
pub struct CallSiteInfo {
    pub callee: String,
    pub call_span: Span,
    /// Span of the callee's `requires` clause that was checked.
    pub contract_span: Span,
    /// Pre-rendered `file:line:col` of that clause.
    pub contract_location: String,
}

/// Checks every `ensures` clause of one function against its `requires`.
pub fn check_function(
    function: &HirFn,
    module: crate::hir::ModuleId,
    defs: &[DefData],
) -> Vec<ContractObligation> {
    if function.ensures.is_empty() {
        return Vec::new();
    }
    let unstable = unstable_locals(function);
    let names = LocalNames::new(function);
    let pre = Translator {
        names: &names,
        unstable: &unstable,
        defs,
        state: State::Pre,
    };
    let post = Translator {
        names: &names,
        unstable: &unstable,
        defs,
        state: State::Post,
    };

    let assumption_props: Vec<Prop> = function
        .requires
        .iter()
        .map(|requires| pre.translate(requires))
        .collect();
    let assumption_texts: Vec<String> = function
        .requires
        .iter()
        .map(|requires| canonical(requires, &names, defs))
        .collect();
    let context = qpt::Context::from_assumptions(assumption_props.clone());

    let mut obligations = Vec::new();
    for (index, ensures) in function.ensures.iter().enumerate() {
        let goal = post.translate(ensures);
        let checked = check_goal(&context, &assumption_props, &goal);
        let countermodel = if checked.status == VerificationStatus::Unproven {
            find_countermodel(&assumption_props, &goal)
        } else {
            None
        };

        obligations.push(ContractObligation {
            function: function.name.clone(),
            module,
            kind: ContractKind::Ensures,
            index,
            span: ensures.span,
            expression: canonical(ensures, &names, defs),
            assumptions: assumption_texts.clone(),
            context: context.clone(),
            goal,
            status: checked.status,
            kernel_error: checked.kernel_error,
            proof: checked.proof,
            refuted: checked.refuted,
            vacuous: checked.vacuous,
            countermodel,
            call_site: None,
        });
    }
    obligations
}

/// Maps QPT outcomes to a contract status.
///
/// Only kernel acceptance counts: a rejected proof attempt (or no attempt at
/// all) is never evidence that the goal is false, so it stays `UNPROVEN`.
fn classify(
    goal: Option<VerificationStatus>,
    refutation: Option<VerificationStatus>,
) -> VerificationStatus {
    if goal == Some(VerificationStatus::Verified) {
        VerificationStatus::Verified
    } else if refutation == Some(VerificationStatus::Verified) {
        VerificationStatus::Invalid
    } else {
        VerificationStatus::Unproven
    }
}

/// One abstracted goal checked by QPT.
struct Checked {
    status: VerificationStatus,
    proof: Option<Term>,
    refuted: bool,
    kernel_error: Option<KernelError>,
    vacuous: bool,
}

/// Proves, or refutes, `goal` under `assumptions`. QPT is the only authority:
/// a rejected candidate never produces `INVALID`.
fn check_goal(context: &qpt::Context, assumptions: &[Prop], goal: &Prop) -> Checked {
    // QPT evidence that the assumptions are inconsistent. Any goal follows,
    // so a vacuous obligation can never fall through to INVALID.
    let vacuous_false = {
        let mut prover = Prover::new();
        match prover.prove(&mut assumptions.to_vec(), &Prop::False) {
            Some(term)
                if qpt::verify(context, &Prop::False, Some(&term), Limits::default()).status
                    == VerificationStatus::Verified =>
            {
                Some(term)
            }
            _ => None,
        }
    };

    // 1. Attempt a proof of the goal. QPT judges the candidate.
    let goal_term = match &vacuous_false {
        Some(false_term) => {
            let term = Term::FalseElim(Box::new(false_term.clone()));
            if qpt::verify(context, goal, Some(&term), Limits::default()).status
                == VerificationStatus::Verified
            {
                Some(term)
            } else {
                Prover::new().prove(&mut assumptions.to_vec(), goal)
            }
        }
        None => Prover::new().prove(&mut assumptions.to_vec(), goal),
    };
    let goal_result = goal_term
        .as_ref()
        .map(|term| qpt::verify(context, goal, Some(term), Limits::default()));

    // 2. If the goal is not verified, attempt a refutation: Γ ⊢ ¬goal.
    let negated = Prop::imp(goal.clone(), Prop::False);
    let refutation_term = if goal_result
        .as_ref()
        .is_some_and(|result| result.status == VerificationStatus::Verified)
    {
        None
    } else {
        Prover::new().prove(&mut assumptions.to_vec(), &negated)
    };
    let refutation_result = refutation_term
        .as_ref()
        .map(|term| qpt::verify(context, &negated, Some(term), Limits::default()));

    // 3. Only kernel acceptance decides. A rejected attempt is not a
    //    counterexample and stays UNPROVEN.
    let status = classify(
        goal_result.as_ref().map(|result| result.status),
        refutation_result.as_ref().map(|result| result.status),
    );
    let (proof, refuted, kernel_error) = match status {
        VerificationStatus::Verified => (goal_term, false, None),
        VerificationStatus::Invalid => (refutation_term, true, None),
        VerificationStatus::Unproven => {
            let rejection = goal_result
                .and_then(|result| result.error)
                .or_else(|| refutation_result.and_then(|result| result.error));
            (None, false, rejection)
        }
    };
    Checked {
        status,
        proof,
        refuted,
        kernel_error,
        vacuous: vacuous_false.is_some(),
    }
}

/// True when a contract expression contains an assignment or a mutable
/// borrow. Contracts are assertions, not code: mutating state (or taking
/// `&mut`, through which a callee could mutate) is rejected. Any mutation of
/// caller state needs one of these, so this check is complete enough to be
/// sound; calls with only shared arguments cannot mutate the caller.
pub fn contains_mutation(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Unary {
            op: UnaryOp::RefMut,
            ..
        } => true,
        HirExprKind::Tuple(elements) => elements.iter().any(contains_mutation),
        HirExprKind::Struct { fields, .. } => {
            fields.iter().any(|field| contains_mutation(&field.value))
        }
        HirExprKind::Field { base, .. } => contains_mutation(base),
        HirExprKind::Call { callee, args, .. } => {
            contains_mutation(callee) || args.iter().any(contains_mutation)
        }
        HirExprKind::Block(block) => block_contains_mutation(block),
        HirExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            contains_mutation(cond)
                || block_contains_mutation(then_block)
                || else_branch.as_deref().is_some_and(contains_mutation)
        }
        HirExprKind::While { cond, body } => {
            contains_mutation(cond) || block_contains_mutation(body)
        }
        HirExprKind::For {
            start, end, body, ..
        } => contains_mutation(start) || contains_mutation(end) || block_contains_mutation(body),
        HirExprKind::Match { scrutinee, arms } => {
            contains_mutation(scrutinee) || arms.iter().any(|arm| contains_mutation(&arm.body))
        }
        HirExprKind::Return(value) => value.as_deref().is_some_and(contains_mutation),
        HirExprKind::ToText(inner) => contains_mutation(inner),
        HirExprKind::Unary { operand, .. } => contains_mutation(operand),
        HirExprKind::Binary { lhs, rhs, .. } => contains_mutation(lhs) || contains_mutation(rhs),
        _ => false,
    }
}

fn block_contains_mutation(block: &HirBlock) -> bool {
    block.stmts.iter().any(|statement| match statement {
        // The mutation this check exists for.
        HirStmt::Assign(_) => true,
        HirStmt::Let(statement) => contains_mutation(&statement.init),
        HirStmt::Print(statement) => contains_mutation(&statement.value),
        HirStmt::Expr(expr) => contains_mutation(expr),
    }) || block.tail.as_deref().is_some_and(contains_mutation)
}

// ---------------------------------------------------------------------------
// Which locals may change between entry and exit?
// ---------------------------------------------------------------------------

/// Locals whose value may differ between the precondition state and the
/// postcondition state. Conservative: anything assigned, mutably borrowed,
/// possibly moved (non-`Copy` types), a `&mut` parameter or `result`.
fn unstable_locals(function: &HirFn) -> HashSet<LocalId> {
    let mut unstable = HashSet::new();
    for (index, local) in function.locals.iter().enumerate() {
        let id = LocalId(index as u32);
        // `result` is only meaningful after the body.
        if local.name == "result" {
            unstable.insert(id);
            continue;
        }
        if matches!(local.ty, Type::Ref { mutable: true, .. }) {
            unstable.insert(id);
        }
        // Non-`Copy` values can move; a moved-from local is not stable.
        if may_move(&local.ty) {
            unstable.insert(id);
        }
    }
    scan_block(&function.body, &mut unstable);
    unstable
}

/// Conservative "not known to be Copy": Text, aggregates and generic params.
fn may_move(ty: &Type) -> bool {
    match ty {
        Type::Text | Type::Tuple(_) | Type::Adt { .. } | Type::Param(_) => true,
        Type::Fn { .. } | Type::Ref { .. } | Type::Int | Type::Bool | Type::Unit | Type::Never => {
            false
        }
        Type::Error => false,
    }
}

fn scan_block(block: &HirBlock, unstable: &mut HashSet<LocalId>) {
    for statement in &block.stmts {
        match statement {
            HirStmt::Let(statement) => scan_expr(&statement.init, unstable),
            HirStmt::Assign(statement) => {
                // Writing any part of a place invalidates its root local.
                unstable.insert(statement.place.local);
                scan_expr(&statement.value, unstable);
            }
            HirStmt::Print(statement) => scan_expr(&statement.value, unstable),
            HirStmt::Expr(expr) => scan_expr(expr, unstable),
        }
    }
    if let Some(tail) = &block.tail {
        scan_expr(tail, unstable);
    }
}

fn scan_expr(expr: &HirExpr, unstable: &mut HashSet<LocalId>) {
    match &expr.kind {
        HirExprKind::Unary {
            op: UnaryOp::RefMut,
            operand,
        } => {
            if let Some(root) = place_root(operand) {
                unstable.insert(root);
            }
            scan_expr(operand, unstable);
        }
        HirExprKind::Tuple(elements) => {
            for element in elements {
                scan_expr(element, unstable);
            }
        }
        HirExprKind::Struct { fields, .. } => {
            for field in fields {
                scan_expr(&field.value, unstable);
            }
        }
        HirExprKind::Field { base, .. } => scan_expr(base, unstable),
        HirExprKind::Call { callee, args, .. } => {
            scan_expr(callee, unstable);
            for arg in args {
                scan_expr(arg, unstable);
            }
        }
        HirExprKind::Block(block) => scan_block(block, unstable),
        HirExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            scan_expr(cond, unstable);
            scan_block(then_block, unstable);
            if let Some(branch) = else_branch {
                scan_expr(branch, unstable);
            }
        }
        HirExprKind::While { cond, body } => {
            scan_expr(cond, unstable);
            scan_block(body, unstable);
        }
        HirExprKind::For {
            start, end, body, ..
        } => {
            scan_expr(start, unstable);
            scan_expr(end, unstable);
            scan_block(body, unstable);
        }
        HirExprKind::Match { scrutinee, arms } => {
            scan_expr(scrutinee, unstable);
            for arm in arms {
                scan_expr(&arm.body, unstable);
            }
        }
        HirExprKind::Return(Some(value)) => scan_expr(value, unstable),
        HirExprKind::ToText(inner) => scan_expr(inner, unstable),
        HirExprKind::Unary { operand, .. } => scan_expr(operand, unstable),
        HirExprKind::Binary { lhs, rhs, .. } => {
            scan_expr(lhs, unstable);
            scan_expr(rhs, unstable);
        }
        _ => {}
    }
}

fn place_root(expr: &HirExpr) -> Option<LocalId> {
    match &expr.kind {
        HirExprKind::Local(local) => Some(*local),
        HirExprKind::Field { base, .. } => place_root(base),
        HirExprKind::Unary {
            op: UnaryOp::Deref,
            operand,
        } => place_root(operand),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Host expressions -> QPT propositions
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Pre,
    Post,
}

impl State {
    fn prefix(self) -> &'static str {
        match self {
            State::Pre => "pre:",
            State::Post => "post:",
        }
    }
}

struct Translator<'a> {
    names: &'a LocalNames,
    unstable: &'a HashSet<LocalId>,
    defs: &'a [DefData],
    state: State,
}

impl Translator<'_> {
    fn translate(&self, expr: &HirExpr) -> Prop {
        match &expr.kind {
            HirExprKind::Bool(true) => Prop::True,
            HirExprKind::Bool(false) => Prop::False,
            HirExprKind::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => Prop::and(self.translate(lhs), self.translate(rhs)),
            HirExprKind::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => Prop::or(self.translate(lhs), self.translate(rhs)),
            HirExprKind::Unary {
                op: UnaryOp::Not,
                operand,
            } => Prop::imp(self.translate(operand), Prop::False),
            // `a != b` is exactly `¬(a == b)`; normalizing both to the same
            // atom lets `requires b != 0` match `ensures b != 0`.
            HirExprKind::Binary {
                op: BinaryOp::Ne,
                lhs,
                rhs,
            } => Prop::imp(Prop::Atom(self.equality_atom(lhs, rhs)), Prop::False),
            HirExprKind::Binary {
                op: BinaryOp::Eq,
                lhs,
                rhs,
            } => Prop::Atom(self.equality_atom(lhs, rhs)),
            _ => Prop::Atom(self.atom(expr)),
        }
    }

    fn atom(&self, expr: &HirExpr) -> String {
        let text = canonical(expr, self.names, self.defs);
        if self.is_stable(expr) {
            text
        } else {
            format!("{}{text}", self.state.prefix())
        }
    }

    fn equality_atom(&self, lhs: &HirExpr, rhs: &HirExpr) -> String {
        let text = format!(
            "({} == {})",
            canonical(lhs, self.names, self.defs),
            canonical(rhs, self.names, self.defs)
        );
        if self.is_stable(lhs) && self.is_stable(rhs) {
            text
        } else {
            format!("{}{text}", self.state.prefix())
        }
    }

    fn is_stable(&self, expr: &HirExpr) -> bool {
        let mut locals = HashSet::new();
        collect_locals(expr, &mut locals);
        locals.iter().all(|local| !self.unstable.contains(local))
    }
}

fn collect_locals(expr: &HirExpr, locals: &mut HashSet<LocalId>) {
    match &expr.kind {
        HirExprKind::Local(local) => {
            locals.insert(*local);
        }
        HirExprKind::Tuple(elements) => {
            for element in elements {
                collect_locals(element, locals);
            }
        }
        HirExprKind::Struct { fields, .. } => {
            for field in fields {
                collect_locals(&field.value, locals);
            }
        }
        HirExprKind::Field { base, .. } => collect_locals(base, locals),
        HirExprKind::Call { callee, args, .. } => {
            collect_locals(callee, locals);
            for arg in args {
                collect_locals(arg, locals);
            }
        }
        HirExprKind::Block(block) => collect_block_locals(block, locals),
        HirExprKind::If {
            cond,
            then_block,
            else_branch,
        } => {
            collect_locals(cond, locals);
            collect_block_locals(then_block, locals);
            if let Some(branch) = else_branch {
                collect_locals(branch, locals);
            }
        }
        HirExprKind::While { cond, body } => {
            collect_locals(cond, locals);
            collect_block_locals(body, locals);
        }
        HirExprKind::For {
            start, end, body, ..
        } => {
            collect_locals(start, locals);
            collect_locals(end, locals);
            collect_block_locals(body, locals);
        }
        HirExprKind::Match { scrutinee, arms } => {
            collect_locals(scrutinee, locals);
            for arm in arms {
                collect_locals(&arm.body, locals);
            }
        }
        HirExprKind::Return(Some(value)) => collect_locals(value, locals),
        HirExprKind::ToText(inner) => collect_locals(inner, locals),
        HirExprKind::Unary { operand, .. } => collect_locals(operand, locals),
        HirExprKind::Binary { lhs, rhs, .. } => {
            collect_locals(lhs, locals);
            collect_locals(rhs, locals);
        }
        _ => {}
    }
}

fn collect_block_locals(block: &HirBlock, locals: &mut HashSet<LocalId>) {
    for statement in &block.stmts {
        match statement {
            HirStmt::Let(statement) => collect_locals(&statement.init, locals),
            HirStmt::Assign(statement) => {
                collect_locals(&statement.value, locals);
            }
            HirStmt::Print(statement) => collect_locals(&statement.value, locals),
            HirStmt::Expr(expr) => collect_locals(expr, locals),
        }
    }
    if let Some(tail) = &block.tail {
        collect_locals(tail, locals);
    }
}

// ---------------------------------------------------------------------------
// Canonical expression text (atom identity)
// ---------------------------------------------------------------------------

/// Unique, readable display names for locals. A name that occurs more than
/// once (shadowing) is disambiguated with `#id`, so two different locals can
/// never share an atom.
struct LocalNames {
    names: Vec<String>,
}

impl LocalNames {
    fn new(function: &HirFn) -> Self {
        let mut counts: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
        for local in &function.locals {
            *counts.entry(local.name.as_str()).or_default() += 1;
        }
        let names = function
            .locals
            .iter()
            .enumerate()
            .map(|(id, local)| {
                if counts[local.name.as_str()] > 1 {
                    format!("{}#{id}", local.name)
                } else {
                    local.name.clone()
                }
            })
            .collect();
        LocalNames { names }
    }

    fn get(&self, local: LocalId) -> &str {
        self.names
            .get(local.0 as usize)
            .map(String::as_str)
            .unwrap_or("?")
    }
}

/// Fully parenthesized, formatting-independent rendering. Opaque forms carry
/// their span so two different expressions can never share an atom by
/// accident (sharing atoms is only sound for identical expressions).
fn canonical(expr: &HirExpr, names: &LocalNames, defs: &[DefData]) -> String {
    match &expr.kind {
        HirExprKind::Int(value) => value.to_string(),
        HirExprKind::Bool(value) => value.to_string(),
        HirExprKind::Str(value) => format!("{value:?}"),
        HirExprKind::Local(local) => names.get(*local).to_string(),
        HirExprKind::Item { def, .. } => defs[def.0 as usize].name.clone(),
        HirExprKind::Tuple(elements) => format!(
            "({})",
            elements
                .iter()
                .map(|element| canonical(element, names, defs))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        HirExprKind::Struct { def, fields } => format!(
            "{}{{{}}}",
            defs[def.0 as usize].name,
            fields
                .iter()
                .map(|field| format!("{}: {}", field.name, canonical(&field.value, names, defs)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        HirExprKind::Field { base, name, .. } => {
            format!("{}.{name}", canonical(base, names, defs))
        }
        HirExprKind::Call { callee, args, .. } => format!(
            "{}({})",
            canonical(callee, names, defs),
            args.iter()
                .map(|arg| canonical(arg, names, defs))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        HirExprKind::ToText(inner) => {
            format!("to_string({})", canonical(inner, names, defs))
        }
        HirExprKind::Unary { op, operand } => {
            let operand = canonical(operand, names, defs);
            match op {
                UnaryOp::Neg => format!("(-{operand})"),
                UnaryOp::Not => format!("(!{operand})"),
                UnaryOp::Ref => format!("(&{operand})"),
                UnaryOp::RefMut => format!("(&mut {operand})"),
                UnaryOp::Deref => format!("(*{operand})"),
            }
        }
        HirExprKind::Binary { op, lhs, rhs } => format!(
            "({} {} {})",
            canonical(lhs, names, defs),
            binary_symbol(*op),
            canonical(rhs, names, defs)
        ),
        // Opaque forms: span-tagged so distinct expressions stay distinct.
        other => format!("<{other:?}@{}>", expr.span.start),
    }
}

fn binary_symbol(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Or => "||",
        BinaryOp::And => "&&",
        BinaryOp::Eq => "==",
        BinaryOp::Ne => "!=",
        BinaryOp::Lt => "<",
        BinaryOp::Le => "<=",
        BinaryOp::Gt => ">",
        BinaryOp::Ge => ">=",
        BinaryOp::Add => "+",
        BinaryOp::Sub => "-",
        BinaryOp::Mul => "*",
        BinaryOp::Div => "/",
        BinaryOp::Rem => "%",
    }
}

// ---------------------------------------------------------------------------
// Deterministic proof search (untrusted: QPT checks the result)
// ---------------------------------------------------------------------------

/// Maximum recursion depth of the search; keeps the stack bounded.
const MAX_PROOF_DEPTH: usize = 48;

struct Prover {
    fuel: usize,
    depth: usize,
}

impl Prover {
    fn new() -> Self {
        Prover {
            fuel: 4_000,
            depth: 0,
        }
    }

    /// Searches for a kernel term proving `goal` from `context` (outermost
    /// assumption first). Returns only terms built from kernel constructors.
    fn prove(&mut self, context: &mut Vec<Prop>, goal: &Prop) -> Option<Term> {
        if self.fuel == 0 || self.depth >= MAX_PROOF_DEPTH {
            return None;
        }
        self.fuel -= 1;
        self.depth += 1;
        let result = self.prove_inner(context, goal);
        self.depth -= 1;
        result
    }

    fn prove_inner(&mut self, context: &mut Vec<Prop>, goal: &Prop) -> Option<Term> {
        // Direct assumption.
        if let Some(position) = context.iter().rposition(|assumption| assumption == goal) {
            return Some(Term::Var(de_bruijn(context.len(), position)));
        }
        if *goal == Prop::True {
            return Some(Term::TrueIntro);
        }
        // Ex falso: any goal follows from a false assumption.
        if let Some(position) = context
            .iter()
            .rposition(|assumption| *assumption == Prop::False)
        {
            return Some(Term::FalseElim(Box::new(Term::Var(de_bruijn(
                context.len(),
                position,
            )))));
        }

        // Goal-directed rules.
        match goal {
            Prop::And(left, right) => {
                let left = self.prove(context, left)?;
                let right = self.prove(context, right)?;
                return Some(Term::AndIntro(Box::new(left), Box::new(right)));
            }
            Prop::Imp(antecedent, consequent) => {
                context.push((**antecedent).clone());
                let body = self.prove(context, consequent);
                context.pop();
                return body.map(|body| Term::ImpIntro(Box::new(body)));
            }
            Prop::Or(left, right) => {
                if let Some(term) = self.prove(context, left) {
                    return Some(Term::OrIntroLeft(Box::new(term)));
                }
                if let Some(term) = self.prove(context, right) {
                    return Some(Term::OrIntroRight(Box::new(term)));
                }
            }
            _ => {}
        }

        // Assumption eliminations. The outer variable is captured before any
        // scope is pushed so its de Bruijn index stays valid.
        let len = context.len();
        for position in 0..len {
            let assumption = context[position].clone();
            let variable = Term::Var(de_bruijn(len, position));
            match assumption {
                Prop::And(left, right) => {
                    // Prove the goal under the component, then re-introduce
                    // it and eliminate the conjunction:
                    // `(A → G) (∧E₁ x) : G`.
                    if !context.contains(&left) {
                        context.push(*left);
                        let result = self.prove(context, goal);
                        context.pop();
                        if let Some(subproof) = result {
                            // Replace the temporary assumption by its
                            // derivation: `∧E₁ x`.
                            let component = Term::AndElimLeft(Box::new(variable.clone()));
                            return Some(substitute(&subproof, 0, &component));
                        }
                    }
                    if !context.contains(&right) {
                        context.push(*right);
                        let result = self.prove(context, goal);
                        context.pop();
                        if let Some(subproof) = result {
                            let component = Term::AndElimRight(Box::new(variable));
                            return Some(substitute(&subproof, 0, &component));
                        }
                    }
                }
                Prop::Or(left, right) => {
                    // Do not re-expand the same disjunction inside its own
                    // branch: that would recurse forever.
                    if context.contains(&left) || context.contains(&right) {
                        continue;
                    }
                    context.push(*left);
                    let left_proof = self.prove(context, goal);
                    context.pop();
                    let Some(left_proof) = left_proof else {
                        continue;
                    };
                    context.push(*right);
                    let right_proof = self.prove(context, goal);
                    context.pop();
                    if let Some(right_proof) = right_proof {
                        return Some(Term::OrElim(
                            Box::new(variable),
                            Box::new(left_proof),
                            Box::new(right_proof),
                        ));
                    }
                }
                Prop::Imp(antecedent, consequent) => {
                    if *consequent == *goal
                        && let Some(argument) = self.prove(context, &antecedent)
                    {
                        return Some(Term::ImpElim(Box::new(variable), Box::new(argument)));
                    }
                    if !context.contains(&consequent)
                        && let Some(argument) = self.prove(context, &antecedent)
                    {
                        context.push((*consequent).clone());
                        let result = self.prove(context, goal);
                        context.pop();
                        if let Some(subproof) = result {
                            // Replace the temporary assumption by its
                            // derivation: `(A → B) A`.
                            let consequence = Term::ImpElim(Box::new(variable), Box::new(argument));
                            return Some(substitute(&subproof, 0, &consequence));
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }
}

/// de Bruijn index of the assumption at `position` (0 = innermost).
fn de_bruijn(len: usize, position: usize) -> u32 {
    (len - 1 - position) as u32
}

/// Shifts free variables `>= cutoff` by `amount`.
fn shift(term: &Term, amount: i32, cutoff: u32) -> Term {
    match term {
        Term::Var(index) if *index >= cutoff => Term::Var((*index as i32 + amount) as u32),
        Term::Var(index) => Term::Var(*index),
        Term::TrueIntro => Term::TrueIntro,
        Term::FalseElim(inner) => Term::FalseElim(Box::new(shift(inner, amount, cutoff))),
        Term::AndIntro(left, right) => Term::AndIntro(
            Box::new(shift(left, amount, cutoff)),
            Box::new(shift(right, amount, cutoff)),
        ),
        Term::AndElimLeft(inner) => Term::AndElimLeft(Box::new(shift(inner, amount, cutoff))),
        Term::AndElimRight(inner) => Term::AndElimRight(Box::new(shift(inner, amount, cutoff))),
        Term::OrIntroLeft(inner) => Term::OrIntroLeft(Box::new(shift(inner, amount, cutoff))),
        Term::OrIntroRight(inner) => Term::OrIntroRight(Box::new(shift(inner, amount, cutoff))),
        Term::OrElim(scrutinee, left, right) => Term::OrElim(
            Box::new(shift(scrutinee, amount, cutoff)),
            Box::new(shift(left, amount, cutoff + 1)),
            Box::new(shift(right, amount, cutoff + 1)),
        ),
        Term::ImpIntro(inner) => Term::ImpIntro(Box::new(shift(inner, amount, cutoff + 1))),
        Term::ImpElim(function, argument) => Term::ImpElim(
            Box::new(shift(function, amount, cutoff)),
            Box::new(shift(argument, amount, cutoff)),
        ),
    }
}

/// Replaces `Var(target)` by `replacement` and removes it from the context
/// (indices above it are decremented). `replacement` is expressed in the
/// context outside the substitution; `target` must start at `0`.
fn substitute(term: &Term, target: u32, replacement: &Term) -> Term {
    match term {
        Term::Var(index) if *index == target => shift(replacement, target as i32, 0),
        Term::Var(index) if *index > target => Term::Var(index - 1),
        Term::Var(index) => Term::Var(*index),
        Term::TrueIntro => Term::TrueIntro,
        Term::FalseElim(inner) => Term::FalseElim(Box::new(substitute(inner, target, replacement))),
        Term::AndIntro(left, right) => Term::AndIntro(
            Box::new(substitute(left, target, replacement)),
            Box::new(substitute(right, target, replacement)),
        ),
        Term::AndElimLeft(inner) => {
            Term::AndElimLeft(Box::new(substitute(inner, target, replacement)))
        }
        Term::AndElimRight(inner) => {
            Term::AndElimRight(Box::new(substitute(inner, target, replacement)))
        }
        Term::OrIntroLeft(inner) => {
            Term::OrIntroLeft(Box::new(substitute(inner, target, replacement)))
        }
        Term::OrIntroRight(inner) => {
            Term::OrIntroRight(Box::new(substitute(inner, target, replacement)))
        }
        Term::OrElim(scrutinee, left, right) => Term::OrElim(
            Box::new(substitute(scrutinee, target, replacement)),
            Box::new(substitute(left, target + 1, replacement)),
            Box::new(substitute(right, target + 1, replacement)),
        ),
        Term::ImpIntro(inner) => {
            Term::ImpIntro(Box::new(substitute(inner, target + 1, replacement)))
        }
        Term::ImpElim(function, argument) => Term::ImpElim(
            Box::new(substitute(function, target, replacement)),
            Box::new(substitute(argument, target, replacement)),
        ),
    }
}

// ---------------------------------------------------------------------------
// Explanatory countermodels (never decide a status)
// ---------------------------------------------------------------------------

/// Finds a valuation where all assumptions hold and the goal fails, if the
/// atom space is small enough to enumerate.
fn find_countermodel(assumptions: &[Prop], goal: &Prop) -> Option<String> {
    let mut atoms = Vec::new();
    for assumption in assumptions {
        collect_atoms(assumption, &mut atoms);
    }
    collect_atoms(goal, &mut atoms);
    atoms.sort();
    atoms.dedup();
    if atoms.len() > 10 {
        return None;
    }
    let values: Vec<bool> = (0..atoms.len()).map(|_| false).collect();
    let mut values = values;
    for mask in 0..(1u32 << atoms.len()) {
        for (index, value) in values.iter_mut().enumerate() {
            *value = mask & (1 << index) != 0;
        }
        let environment: std::collections::HashMap<&str, bool> = atoms
            .iter()
            .map(String::as_str)
            .zip(values.iter().copied())
            .collect();
        let holds = assumptions
            .iter()
            .all(|assumption| evaluate(assumption, &environment));
        if holds && !evaluate(goal, &environment) {
            return Some(
                atoms
                    .iter()
                    .zip(values.iter())
                    .map(|(atom, value)| format!("{atom} = {value}"))
                    .collect::<Vec<_>>()
                    .join(", "),
            );
        }
    }
    None
}

fn collect_atoms(prop: &Prop, atoms: &mut Vec<String>) {
    match prop {
        Prop::Atom(atom) => atoms.push(atom.clone()),
        Prop::And(left, right) | Prop::Or(left, right) | Prop::Imp(left, right) => {
            collect_atoms(left, atoms);
            collect_atoms(right, atoms);
        }
        Prop::True | Prop::False => {}
    }
}

fn evaluate(prop: &Prop, environment: &std::collections::HashMap<&str, bool>) -> bool {
    match prop {
        Prop::True => true,
        Prop::False => false,
        Prop::Atom(atom) => environment.get(atom.as_str()).copied().unwrap_or(false),
        Prop::And(left, right) => evaluate(left, environment) && evaluate(right, environment),
        Prop::Or(left, right) => evaluate(left, environment) || evaluate(right, environment),
        Prop::Imp(left, right) => !evaluate(left, environment) || evaluate(right, environment),
    }
}

// ---------------------------------------------------------------------------
// Call-site preconditions (R4.2)
// ---------------------------------------------------------------------------

/// Checks every call to a contracted function in `functions`.
///
/// Facts are tracked flow-sensitively: branch conditions are assumed inside
/// their branch, and any fact mentioning a local is discarded when that local
/// is assigned, mutably borrowed or possibly moved. Facts are therefore never
/// stale.
pub fn check_call_sites(
    functions: &[(crate::hir::ModuleId, HirFn)],
    resolution: &Resolution,
) -> Vec<ContractObligation> {
    let by_def: HashMap<DefId, (crate::hir::ModuleId, &HirFn)> = functions
        .iter()
        .map(|(module, function)| (function.def, (*module, function)))
        .collect();
    let mut obligations = Vec::new();
    for (module, function) in functions {
        let names = LocalNames::new(function);
        let mut checker = CallChecker {
            by_def: &by_def,
            resolution,
            caller: function,
            module: *module,
            names: &names,
            obligations: Vec::new(),
        };
        checker.walk_function();
        obligations.extend(checker.obligations);
    }
    obligations
}

struct CallChecker<'a> {
    by_def: &'a HashMap<DefId, (crate::hir::ModuleId, &'a HirFn)>,
    resolution: &'a Resolution,
    caller: &'a HirFn,
    module: crate::hir::ModuleId,
    names: &'a LocalNames,
    obligations: Vec<ContractObligation>,
}

/// A fact known at some program point, with the expression it came from so it
/// can be invalidated when that expression's locals change.
#[derive(Clone)]
struct Fact {
    expr: HirExpr,
    prop: Prop,
    text: String,
}

type Facts = Vec<Fact>;

impl CallChecker<'_> {
    fn walk_function(&mut self) {
        let body = self.caller.body.clone();
        let requires = self.caller.requires.clone();
        let mut facts = Facts::new();
        for clause in &requires {
            let prop = self.translate(clause);
            let text = canonical(clause, self.names, &self.resolution.defs);
            self.add_fact(&mut facts, clause, prop, text);
        }
        self.walk_block(&body, &mut facts);
    }

    fn translate(&self, expr: &HirExpr) -> Prop {
        // Call-site facts are flow-sensitive: atom identity is state-free and
        // stale facts are removed by the walk, so no pre/post tagging is
        // needed (and no local is treated as globally unstable here).
        let unstable = HashSet::new();
        Translator {
            names: self.names,
            unstable: &unstable,
            defs: &self.resolution.defs,
            state: State::Pre,
        }
        .translate(expr)
    }

    fn location(&self, module: crate::hir::ModuleId, span: Span) -> String {
        let data = self.resolution.module(module);
        let index = crate::diag::LineIndex::new(&data.source);
        format!(
            "{}:{}",
            data.path.display(),
            index.render_span(&data.source, span)
        )
    }

    fn add_fact(&self, facts: &mut Facts, expr: &HirExpr, prop: Prop, text: String) {
        if facts.iter().any(|fact| fact.prop == prop) {
            return;
        }
        facts.push(Fact {
            expr: expr.clone(),
            prop,
            text,
        });
    }

    fn kill(facts: &mut Facts, local: LocalId) {
        facts.retain(|fact| {
            let mut locals = HashSet::new();
            collect_locals(&fact.expr, &mut locals);
            !locals.contains(&local)
        });
    }

    fn intersect(left: &Facts, right: &Facts) -> Facts {
        left.iter()
            .filter(|fact| right.iter().any(|other| other.prop == fact.prop))
            .cloned()
            .collect()
    }

    fn walk_block(&mut self, block: &HirBlock, facts: &mut Facts) {
        for statement in &block.stmts {
            match statement {
                HirStmt::Let(statement) => self.walk_expr(&statement.init, facts),
                HirStmt::Assign(statement) => {
                    self.walk_expr(&statement.value, facts);
                    // The place changes: every fact about its root is stale.
                    Self::kill(facts, statement.place.local);
                }
                HirStmt::Print(statement) => self.walk_expr(&statement.value, facts),
                HirStmt::Expr(expr) => self.walk_expr(expr, facts),
            }
        }
        if let Some(tail) = &block.tail {
            self.walk_expr(tail, facts);
        }
        // Facts about locals declared in this block do not escape it.
        let declared: HashSet<LocalId> = block
            .stmts
            .iter()
            .filter_map(|statement| match statement {
                HirStmt::Let(statement) => Some(statement.local),
                _ => None,
            })
            .collect();
        if !declared.is_empty() {
            facts.retain(|fact| {
                let mut locals = HashSet::new();
                collect_locals(&fact.expr, &mut locals);
                locals.is_disjoint(&declared)
            });
        }
    }

    fn walk_expr(&mut self, expr: &HirExpr, facts: &mut Facts) {
        match &expr.kind {
            HirExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                self.walk_expr(callee, facts);
                for arg in args {
                    self.walk_expr(arg, facts);
                }
                self.check_call(expr, callee, args, type_args, facts);
                // The call may have mutated or consumed its arguments.
                for arg in args {
                    let mut mutated = HashSet::new();
                    scan_expr(arg, &mut mutated);
                    for local in mutated {
                        Self::kill(facts, local);
                    }
                    if may_move(&arg.ty) {
                        let mut locals = HashSet::new();
                        collect_locals(arg, &mut locals);
                        for local in locals {
                            Self::kill(facts, local);
                        }
                    }
                    // A `&mut` reference passed by value mutates its target.
                    let mut locals = HashSet::new();
                    collect_locals(arg, &mut locals);
                    for local in locals {
                        if matches!(
                            self.caller.locals[local.0 as usize].ty,
                            Type::Ref { mutable: true, .. }
                        ) {
                            Self::kill(facts, local);
                        }
                    }
                }
            }
            HirExprKind::If {
                cond,
                then_block,
                else_branch,
            } => {
                self.walk_expr(cond, facts);
                let prop = self.translate(cond);
                let text = canonical(cond, self.names, &self.resolution.defs);
                let mut then_facts = facts.clone();
                self.add_fact(&mut then_facts, cond, prop.clone(), text.clone());
                self.walk_block(then_block, &mut then_facts);

                let mut else_facts = facts.clone();
                self.add_fact(
                    &mut else_facts,
                    cond,
                    Prop::imp(prop, Prop::False),
                    format!("!{text}"),
                );
                if let Some(branch) = else_branch {
                    self.walk_expr(branch, &mut else_facts);
                }
                *facts = Self::intersect(&then_facts, &else_facts);
            }
            HirExprKind::While { cond, body } => {
                self.walk_expr(cond, facts);
                let prop = self.translate(cond);
                let text = canonical(cond, self.names, &self.resolution.defs);
                let mut body_facts = facts.clone();
                self.add_fact(&mut body_facts, cond, prop, text);
                self.walk_block(body, &mut body_facts);
                // Keep only facts that survive one iteration. No `¬cond`
                // afterwards: the body may mutate the condition's locals.
                *facts = Self::intersect(facts, &body_facts);
            }
            HirExprKind::For {
                start, end, body, ..
            } => {
                self.walk_expr(start, facts);
                self.walk_expr(end, facts);
                let mut body_facts = facts.clone();
                self.walk_block(body, &mut body_facts);
                *facts = Self::intersect(facts, &body_facts);
            }
            HirExprKind::Match { scrutinee, arms } => {
                self.walk_expr(scrutinee, facts);
                let mut merged: Option<Facts> = None;
                for arm in arms {
                    let mut arm_facts = facts.clone();
                    self.walk_expr(&arm.body, &mut arm_facts);
                    let mut bound = HashSet::new();
                    pattern_locals(&arm.pattern, &mut bound);
                    arm_facts.retain(|fact| {
                        let mut locals = HashSet::new();
                        collect_locals(&fact.expr, &mut locals);
                        locals.is_disjoint(&bound)
                    });
                    merged = Some(match merged {
                        Some(previous) => Self::intersect(&previous, &arm_facts),
                        None => arm_facts,
                    });
                }
                if let Some(merged) = merged {
                    *facts = merged;
                }
            }
            HirExprKind::Block(block) => self.walk_block(block, facts),
            HirExprKind::Tuple(elements) => {
                for element in elements {
                    self.walk_expr(element, facts);
                }
            }
            HirExprKind::Struct { fields, .. } => {
                for field in fields {
                    self.walk_expr(&field.value, facts);
                }
            }
            HirExprKind::Field { base, .. } => self.walk_expr(base, facts),
            HirExprKind::Return(Some(value)) => self.walk_expr(value, facts),
            HirExprKind::Unary { operand, .. } => self.walk_expr(operand, facts),
            HirExprKind::Binary { lhs, rhs, .. } => {
                self.walk_expr(lhs, facts);
                self.walk_expr(rhs, facts);
            }
            _ => {}
        }
    }

    fn callee_name(&self, def: DefId, type_args: &[Type]) -> String {
        let name = &self.resolution.def(def).name;
        if type_args.is_empty() {
            name.clone()
        } else {
            format!(
                "{name}<{}>",
                type_args
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
    }

    fn check_call(
        &mut self,
        call: &HirExpr,
        callee: &HirExpr,
        args: &[HirExpr],
        type_args: &[Type],
        facts: &Facts,
    ) {
        let HirExprKind::Item { def, .. } = &callee.kind else {
            return;
        };
        let def = *def;
        let by_def = self.by_def;
        let Some((callee_module, callee_fn)) = by_def.get(&def).copied() else {
            return;
        };
        if callee_fn.requires.is_empty() || callee_fn.params.len() != args.len() {
            return;
        }

        // Substitute the formal parameters by the actual arguments.
        let bindings: HashMap<LocalId, HirExpr> = callee_fn
            .params
            .iter()
            .zip(args)
            .map(|(param, arg)| (param.local, arg.clone()))
            .collect();
        let callee_name = self.callee_name(def, type_args);
        let assumptions: Vec<Prop> = facts.iter().map(|fact| fact.prop.clone()).collect();
        let assumption_texts: Vec<String> = facts.iter().map(|fact| fact.text.clone()).collect();
        let context = qpt::Context::from_assumptions(assumptions.clone());

        let requirements: Vec<(usize, HirExpr, Span)> = callee_fn
            .requires
            .iter()
            .enumerate()
            .map(|(index, clause)| (index, substitute_params(clause, &bindings), clause.span))
            .collect();

        for (index, substituted, contract_span) in requirements {
            let goal = self.translate(&substituted);
            let checked = check_goal(&context, &assumptions, &goal);
            let countermodel = if checked.status == VerificationStatus::Unproven {
                find_countermodel(&assumptions, &goal)
            } else {
                None
            };
            let expression = canonical(&substituted, self.names, &self.resolution.defs);
            let contract_location = self.location(callee_module, contract_span);
            self.obligations.push(ContractObligation {
                function: self.caller.name.clone(),
                module: self.module,
                kind: ContractKind::Requires,
                index,
                span: call.span,
                expression,
                assumptions: assumption_texts.clone(),
                context: context.clone(),
                goal,
                status: checked.status,
                kernel_error: checked.kernel_error,
                proof: checked.proof,
                refuted: checked.refuted,
                vacuous: checked.vacuous,
                countermodel,
                call_site: Some(CallSiteInfo {
                    callee: callee_name.clone(),
                    call_span: call.span,
                    contract_span,
                    contract_location,
                }),
            });
        }
    }
}

fn pattern_locals(pattern: &crate::hir::HirPattern, locals: &mut HashSet<LocalId>) {
    use crate::hir::HirPatternKind;
    match &pattern.kind {
        HirPatternKind::Binding { local, .. } => {
            locals.insert(*local);
        }
        HirPatternKind::Variant { args, .. } => {
            for arg in args {
                pattern_locals(arg, locals);
            }
        }
        HirPatternKind::Tuple(patterns) => {
            for pattern in patterns {
                pattern_locals(pattern, locals);
            }
        }
        HirPatternKind::Wildcard
        | HirPatternKind::Int(_)
        | HirPatternKind::Bool(_)
        | HirPatternKind::Error => {}
    }
}

/// Substitutes formal parameters by actual argument expressions. Locals are
/// matched by identity, so shadowing and capture are impossible by design;
/// spans and types of untouched nodes are preserved.
fn substitute_params(expr: &HirExpr, bindings: &HashMap<LocalId, HirExpr>) -> HirExpr {
    let kind = match &expr.kind {
        HirExprKind::Local(local) => match bindings.get(local) {
            Some(replacement) => return replacement.clone(),
            None => HirExprKind::Local(*local),
        },
        HirExprKind::Int(value) => HirExprKind::Int(*value),
        HirExprKind::Bool(value) => HirExprKind::Bool(*value),
        HirExprKind::Str(value) => HirExprKind::Str(value.clone()),
        HirExprKind::Input => HirExprKind::Input,
        HirExprKind::Item { def, args } => HirExprKind::Item {
            def: *def,
            args: args.clone(),
        },
        HirExprKind::Tuple(elements) => HirExprKind::Tuple(
            elements
                .iter()
                .map(|element| substitute_params(element, bindings))
                .collect(),
        ),
        HirExprKind::Struct { def, fields } => HirExprKind::Struct {
            def: *def,
            fields: fields
                .iter()
                .map(|field| crate::hir::HirFieldInit {
                    index: field.index,
                    name: field.name.clone(),
                    value: substitute_params(&field.value, bindings),
                    span: field.span,
                })
                .collect(),
        },
        HirExprKind::Field { base, index, name } => HirExprKind::Field {
            base: Box::new(substitute_params(base, bindings)),
            index: *index,
            name: name.clone(),
        },
        HirExprKind::Call {
            callee,
            args,
            type_args,
        } => HirExprKind::Call {
            callee: Box::new(substitute_params(callee, bindings)),
            args: args
                .iter()
                .map(|arg| substitute_params(arg, bindings))
                .collect(),
            type_args: type_args.clone(),
        },
        HirExprKind::Block(block) => HirExprKind::Block(substitute_block(block, bindings)),
        HirExprKind::If {
            cond,
            then_block,
            else_branch,
        } => HirExprKind::If {
            cond: Box::new(substitute_params(cond, bindings)),
            then_block: substitute_block(then_block, bindings),
            else_branch: else_branch
                .as_ref()
                .map(|branch| Box::new(substitute_params(branch, bindings))),
        },
        HirExprKind::While { cond, body } => HirExprKind::While {
            cond: Box::new(substitute_params(cond, bindings)),
            body: substitute_block(body, bindings),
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
            start: Box::new(substitute_params(start, bindings)),
            end: Box::new(substitute_params(end, bindings)),
            inclusive: *inclusive,
            body: substitute_block(body, bindings),
        },
        HirExprKind::Match { scrutinee, arms } => HirExprKind::Match {
            scrutinee: Box::new(substitute_params(scrutinee, bindings)),
            arms: arms
                .iter()
                .map(|arm| crate::hir::HirMatchArm {
                    pattern: arm.pattern.clone(),
                    body: substitute_params(&arm.body, bindings),
                    span: arm.span,
                })
                .collect(),
        },
        HirExprKind::Return(value) => HirExprKind::Return(
            value
                .as_ref()
                .map(|value| Box::new(substitute_params(value, bindings))),
        ),
        HirExprKind::Break => HirExprKind::Break,
        HirExprKind::Continue => HirExprKind::Continue,
        HirExprKind::ToText(inner) => {
            HirExprKind::ToText(Box::new(substitute_params(inner, bindings)))
        }
        HirExprKind::Unary { op, operand } => HirExprKind::Unary {
            op: *op,
            operand: Box::new(substitute_params(operand, bindings)),
        },
        HirExprKind::Binary { op, lhs, rhs } => HirExprKind::Binary {
            op: *op,
            lhs: Box::new(substitute_params(lhs, bindings)),
            rhs: Box::new(substitute_params(rhs, bindings)),
        },
        HirExprKind::Error => HirExprKind::Error,
    };
    HirExpr {
        kind,
        ty: expr.ty.clone(),
        span: expr.span,
    }
}

fn substitute_block(block: &HirBlock, bindings: &HashMap<LocalId, HirExpr>) -> HirBlock {
    HirBlock {
        stmts: block
            .stmts
            .iter()
            .map(|statement| match statement {
                HirStmt::Let(statement) => HirStmt::Let(crate::hir::HirLet {
                    local: statement.local,
                    name: statement.name.clone(),
                    mutable: statement.mutable,
                    ty: statement.ty.clone(),
                    init: substitute_params(&statement.init, bindings),
                    span: statement.span,
                }),
                HirStmt::Assign(statement) => HirStmt::Assign(crate::hir::HirAssign {
                    place: statement.place.clone(),
                    value: substitute_params(&statement.value, bindings),
                    span: statement.span,
                }),
                HirStmt::Print(statement) => HirStmt::Print(crate::hir::HirPrint {
                    value: substitute_params(&statement.value, bindings),
                    newline: statement.newline,
                    span: statement.span,
                }),
                HirStmt::Expr(expr) => HirStmt::Expr(substitute_params(expr, bindings)),
            })
            .collect(),
        tail: block
            .tail
            .as_ref()
            .map(|tail| Box::new(substitute_params(tail, bindings))),
        ty: block.ty.clone(),
        span: block.span,
    }
}

/// First unsupported form in a contract expression, if any.
///
/// Contracts are assertion expressions: statement-like forms (blocks with
/// bindings, loops, `match`, `return`, ...) are rejected so contract local
/// identities stay simple and substitution cannot leave callee locals behind.
pub fn unsupported_contract_form(expr: &HirExpr) -> Option<Span> {
    match &expr.kind {
        HirExprKind::Block(_)
        | HirExprKind::While { .. }
        | HirExprKind::For { .. }
        | HirExprKind::Match { .. }
        | HirExprKind::Return(_)
        | HirExprKind::Break
        | HirExprKind::Continue => Some(expr.span),
        HirExprKind::Tuple(elements) => elements.iter().find_map(unsupported_contract_form),
        HirExprKind::Struct { fields, .. } => fields
            .iter()
            .find_map(|field| unsupported_contract_form(&field.value)),
        HirExprKind::Field { base, .. } => unsupported_contract_form(base),
        HirExprKind::Call { callee, args, .. } => unsupported_contract_form(callee)
            .or_else(|| args.iter().find_map(unsupported_contract_form)),
        HirExprKind::If {
            cond,
            then_block,
            else_branch,
        } => unsupported_contract_form(cond)
            .or_else(|| {
                then_block.stmts.first().map(|statement| match statement {
                    HirStmt::Let(statement) => statement.span,
                    HirStmt::Assign(statement) => statement.span,
                    HirStmt::Print(statement) => statement.span,
                    HirStmt::Expr(expr) => expr.span,
                })
            })
            .or_else(|| {
                then_block
                    .tail
                    .as_deref()
                    .and_then(unsupported_contract_form)
            })
            .or_else(|| match else_branch {
                Some(branch) => unsupported_contract_form(branch),
                None => None,
            }),
        HirExprKind::ToText(inner) => unsupported_contract_form(inner),
        HirExprKind::Unary { operand, .. } => unsupported_contract_form(operand),
        HirExprKind::Binary { lhs, rhs, .. } => {
            unsupported_contract_form(lhs).or_else(|| unsupported_contract_form(rhs))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(name: &str) -> Prop {
        Prop::Atom(name.to_string())
    }

    /// Every term the prover returns must be accepted by QPT.
    fn prove_checked(assumptions: Vec<Prop>, goal: Prop) -> Option<Term> {
        let mut context = assumptions.clone();
        let term = Prover::new().prove(&mut context, &goal)?;
        let kernel = qpt::Context::from_assumptions(assumptions);
        let result = qpt::verify(&kernel, &goal, Some(&term), Limits::default());
        assert_eq!(
            result.status,
            VerificationStatus::Verified,
            "prover returned a term QPT rejects for {goal}: {:?}",
            result.error
        );
        Some(term)
    }

    #[test]
    fn proves_direct_assumptions() {
        assert!(prove_checked(vec![atom("A")], atom("A")).is_some());
        assert!(prove_checked(vec![atom("A"), atom("B")], atom("A")).is_some());
    }

    #[test]
    fn proves_conjunction_elimination() {
        assert!(prove_checked(vec![Prop::and(atom("A"), atom("B"))], atom("A")).is_some());
        assert!(prove_checked(vec![Prop::and(atom("A"), atom("B"))], atom("B")).is_some());
    }

    #[test]
    fn proves_disjunction_elimination() {
        assert!(
            prove_checked(
                vec![
                    Prop::or(atom("A"), atom("B")),
                    Prop::imp(atom("A"), atom("C")),
                    Prop::imp(atom("B"), atom("C"))
                ],
                atom("C")
            )
            .is_some()
        );
    }

    #[test]
    fn proves_modus_ponens() {
        assert!(
            prove_checked(vec![Prop::imp(atom("A"), atom("B")), atom("A")], atom("B")).is_some()
        );
    }

    #[test]
    fn proves_negations_and_refutations() {
        // ¬A, A ⊢ ⊥
        assert!(
            prove_checked(
                vec![Prop::imp(atom("A"), Prop::False), atom("A")],
                Prop::False
            )
            .is_some()
        );
        // ⊢ ¬¬(A → A)
        let goal = Prop::imp(
            Prop::imp(Prop::imp(atom("A"), atom("A")), Prop::False),
            Prop::False,
        );
        assert!(prove_checked(vec![], goal).is_some());
    }

    #[test]
    fn status_classification_requires_kernel_acceptance() {
        use VerificationStatus::*;
        // Accepted goal proof.
        assert_eq!(classify(Some(Verified), None), Verified);
        // Rejected goal proof is not a counterexample.
        assert_eq!(classify(Some(Invalid), None), Unproven);
        assert_eq!(classify(Some(Invalid), Some(Invalid)), Unproven);
        // Accepted refutation.
        assert_eq!(classify(Some(Invalid), Some(Verified)), Invalid);
        assert_eq!(classify(None, Some(Verified)), Invalid);
        // Neither.
        assert_eq!(classify(None, None), Unproven);
        assert_eq!(classify(Some(Unproven), Some(Unproven)), Unproven);
        // A goal proof wins over a refutation attempt.
        assert_eq!(classify(Some(Verified), Some(Verified)), Verified);
    }

    #[test]
    fn proves_with_temporary_assumptions_under_binders() {
        // A ∧ B ⊢ A → B: the de Bruijn substitution happens under a binder.
        assert!(
            prove_checked(
                vec![Prop::and(atom("A"), atom("B"))],
                Prop::imp(atom("A"), atom("B"))
            )
            .is_some()
        );
        // (A ∨ B), (A → C → D), (B → C → D) ⊢ C → D: substitution under the
        // disjunction branches and the implication binder.
        assert!(
            prove_checked(
                vec![
                    Prop::or(atom("A"), atom("B")),
                    Prop::imp(atom("A"), Prop::imp(atom("C"), atom("D"))),
                    Prop::imp(atom("B"), Prop::imp(atom("C"), atom("D"))),
                ],
                Prop::imp(atom("C"), atom("D"))
            )
            .is_some()
        );
    }

    #[test]
    fn kernel_rejects_malformed_de_bruijn_indices() {
        // A wrong substitution produces out-of-scope indices; QPT must reject
        // them rather than accept a term.
        let context = qpt::Context::from_assumptions(vec![atom("A")]);
        let result = qpt::verify(&context, &atom("A"), Some(&Term::Var(1)), Limits::default());
        assert_eq!(result.status, VerificationStatus::Invalid);
        assert!(result.error.is_some());
    }

    #[test]
    fn does_not_prove_what_does_not_follow() {
        // A does not entail B.
        assert!(prove_checked(vec![atom("A")], atom("B")).is_none());
        // Nor does A entail its own negation.
        assert!(prove_checked(vec![atom("A")], Prop::imp(atom("A"), Prop::False)).is_none());
    }

    #[test]
    fn countermodels_are_found_and_explained() {
        let model = find_countermodel(&[atom("A")], &atom("B")).expect("countermodel");
        assert!(model.contains("A = true"), "{model}");
        assert!(model.contains("B = false"), "{model}");
        // Entailed goals have no countermodel.
        assert!(find_countermodel(&[Prop::and(atom("A"), atom("B"))], &atom("A")).is_none());
        // Too many atoms: no enumeration, no claim.
        let many: Vec<Prop> = (0..11).map(|i| atom(&format!("A{i}"))).collect();
        assert!(find_countermodel(&many, &atom("A0")).is_none());
    }
}
