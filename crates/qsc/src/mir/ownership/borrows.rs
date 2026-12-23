//! Borrow checking: loan tracking and conflict detection (M8.2).
//!
//! # Model
//!
//! Every `&place` / `&mut place` in MIR creates a [`Loan`] with a deterministic
//! id. A forward may-analysis tracks which loans each local may hold:
//!
//! - `_x = &place` makes `_x` hold the new loan;
//! - `_x = _y` (copy or move) copies `_y`'s loans;
//! - aggregates and calls union the loans of their operands (a returned
//!   reference may derive from any argument - conservative across calls);
//! - any other assignment clears the destination's loans.
//!
//! A loan is **live** at a program point when some local live at that point
//! may hold it. Liveness is ordinary backward local liveness. This is a
//! conservative NLL-style approximation: loans expire at the last use of the
//! references that carry them, not at statement counts or lexical scope.
//!
//! # Loan sources and interprocedural summaries
//!
//! Reference parameters enter a function with *symbolic* loan sources
//! (`Param(i)`): the actual loan lives in the caller and cannot be inspected
//! here. A per-function summary records which parameter indices returned
//! references may derive from. Summaries are computed by a monotone fixed
//! point over the call graph (initialized conservatively to "every reference
//! parameter may be returned"), which also handles mutual recursion.
//! Returning a reference that carries a concrete function-local loan is
//! rejected as dangling (`E0915`).
//!
//! # Reborrowing
//!
//! Explicit reborrows (`&*r`, `&mut *r`) cannot be written: Quintry has no
//! dereference operator. Implicit call-site reborrows are unobservable while
//! references are `Copy` and cannot be accessed through: a call is a single
//! statement, and the parent loan's region already covers it. A parent/child
//! loan model would therefore be speculative complexity without testable
//! semantics, so it is deferred to the milestone that introduces dereference.
//!
//! # Conflict rules
//!
//! At each access (borrow creation, move, write) against the live loans that
//! overlap the accessed place:
//!
//! - shared borrow vs shared loan: allowed;
//! - borrow (any) vs the other kind: `E0911`;
//! - mutable borrow vs mutable loan: `E0912`;
//! - move: `E0913`;
//! - write vs shared loan: `E0914`;
//! - write vs mutable loan: `E0911`.
//!
//! # Place overlap
//!
//! Two places overlap when they share a root local and their projections are
//! compatible element-wise: different `Field` indices are disjoint, different
//! `Downcast` variants are disjoint, and a shorter projection overlaps its
//! extensions (parent/child). A `Field`/`Downcast` mix is conservatively
//! overlapping. There is no `Deref` projection in the language yet.
//!
//! # Conservative restrictions (documented)
//!
//! - Reference parameters are assumed not to alias anything borrowed inside
//!   the function (no points-to analysis across calls).
//! - Reads do not conflict with mutable loans (`E0911` covers borrows and
//!   writes); the language cannot observe reads through references yet.
//! - Reborrowing, lifetimes and reference validity at runtime belong to
//!   M8.3/M8.4.

use std::collections::{BTreeSet, HashMap, VecDeque};

use crate::diag::Span;
use crate::mir::{
    BlockId, ConstValue, LocalId, MirFn, MirProgram, MirType, Operand, Place, Projection, Rvalue,
    Statement, StatementKind, Terminator, TerminatorKind,
};

use super::OwnershipError;

const MAX_ITERATIONS: usize = 100_000;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LoanId(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BorrowKind {
    Shared,
    Mutable,
}

/// A borrow of a place, from creation to expiry.
#[derive(Clone, Debug)]
pub struct Loan {
    pub id: LoanId,
    pub place: Place,
    pub kind: BorrowKind,
    /// Span of the borrowing statement.
    pub origin: Span,
}

/// Runs borrow checking over every function of the program.
pub fn check_borrows(program: &MirProgram) -> Vec<OwnershipError> {
    let summaries = compute_summaries(program);
    let mut errors = Vec::new();
    for function in &program.functions {
        errors.extend(analyze_function(program, function, &summaries));
    }
    errors
}

/// Where a reference may have come from.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LoanSource {
    /// A loan that lives in the caller, passed as a reference parameter.
    Param(u32),
    /// A loan created in this function.
    Loan(LoanId),
}

/// What a function may do with its reference parameters. Computed
/// conservatively and deterministically.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FnSummary {
    /// Parameter indices (positions in `MirFn::params`) whose loans may be
    /// returned by this function.
    pub returned_params: BTreeSet<u32>,
}

/// Which loans a local may hold.
type RefMap = HashMap<LocalId, BTreeSet<LoanSource>>;

fn analyze_function(
    program: &MirProgram,
    function: &MirFn,
    summaries: &[FnSummary],
) -> Vec<OwnershipError> {
    let (loans, loan_at) = discover_loans(function);
    let reference_in = reference_flow(program, function, &loan_at, summaries);
    let (_, live_out) = liveness(function);

    let mut errors = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        let Some(start) = &reference_in[block_index] else {
            continue;
        };
        let live_before = live_before_block(function, block_index, &live_out[block_index]);
        let mut state = start.clone();
        for (statement_index, statement) in block.statements.iter().enumerate() {
            let active = active_loans(&live_before[statement_index], &state);
            check_statement_accesses(program, function, &loans, statement, &active, &mut errors);
            transfer_statement(
                block_index,
                statement_index,
                statement,
                &mut state,
                &loan_at,
                summaries,
            );
        }
        // Dangling reference returns: a returned reference must not carry a
        // loan created in this function.
        if let TerminatorKind::Return(Some(Operand::Copy(place) | Operand::Move(place))) =
            &block.terminator.kind
        {
            let sources = state.get(&place.local).cloned().unwrap_or_default();
            if let Some(LoanSource::Loan(loan_id)) = sources
                .iter()
                .find(|source| matches!(source, LoanSource::Loan(_)))
            {
                let loan = &loans[loan_id.0 as usize];
                errors.push(error(
                    function,
                    "E0915",
                    "cannot return a reference to a local value".to_string(),
                    block.terminator.span,
                    loan,
                ));
            }
        }
    }
    errors
}

/// Computes reference-parameter summaries by a monotone fixed point over the
/// call graph. Starts from the conservative top ("every reference parameter
/// may be returned") and shrinks until stable, which also terminates for
/// recursive and mutually recursive functions.
fn compute_summaries(program: &MirProgram) -> Vec<FnSummary> {
    let mut summaries: Vec<FnSummary> = program
        .functions
        .iter()
        .map(|function| FnSummary {
            returned_params: reference_param_indices(program, function)
                .into_iter()
                .collect(),
        })
        .collect();

    let bound: usize = summaries
        .iter()
        .map(|summary| summary.returned_params.len())
        .sum::<usize>()
        + 1;
    for _ in 0..bound {
        let mut changed = false;
        for (index, function) in program.functions.iter().enumerate() {
            let summary = summarize_function(program, function, &summaries);
            if summary != summaries[index] {
                summaries[index] = summary;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    summaries
}

/// The summary of one function given the current callee summaries.
fn summarize_function(
    program: &MirProgram,
    function: &MirFn,
    summaries: &[FnSummary],
) -> FnSummary {
    let (_, loan_at) = discover_loans(function);
    let reference_in = reference_flow(program, function, &loan_at, summaries);
    let mut returned_params = BTreeSet::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        let Some(state) = &reference_in[block_index] else {
            continue;
        };
        // Replay the block to reach the terminator's state.
        let mut state = state.clone();
        for (statement_index, statement) in block.statements.iter().enumerate() {
            transfer_statement(
                block_index,
                statement_index,
                statement,
                &mut state,
                &loan_at,
                summaries,
            );
        }
        if let TerminatorKind::Return(Some(Operand::Copy(place) | Operand::Move(place))) =
            &block.terminator.kind
            && let Some(sources) = state.get(&place.local)
        {
            for source in sources {
                if let LoanSource::Param(index) = source {
                    returned_params.insert(*index);
                }
            }
        }
    }
    FnSummary { returned_params }
}

/// Indices (into `MirFn::params`) of parameters whose type contains a
/// reference.
fn reference_param_indices(program: &MirProgram, function: &MirFn) -> Vec<u32> {
    let mut indices = Vec::new();
    for (index, param) in function.params.iter().enumerate() {
        let ty = &function.locals[param.0 as usize].ty;
        if contains_reference(program, ty, &mut Vec::new()) {
            indices.push(index as u32);
        }
    }
    indices
}

fn contains_reference(program: &MirProgram, ty: &MirType, visiting: &mut Vec<u32>) -> bool {
    match ty {
        MirType::Ref { .. } => true,
        MirType::Tuple(elems) => elems
            .iter()
            .any(|elem| contains_reference(program, elem, visiting)),
        MirType::Fn { params, ret } => {
            params
                .iter()
                .any(|param| contains_reference(program, param, visiting))
                || contains_reference(program, ret, visiting)
        }
        MirType::Adt(adt) => {
            if visiting.contains(&adt.0) {
                return false;
            }
            visiting.push(adt.0);
            let info = &program.adts[adt.0 as usize];
            let result = match info.kind {
                crate::mir::AdtKind::Struct => info
                    .fields
                    .iter()
                    .any(|field| contains_reference(program, field, visiting)),
                crate::mir::AdtKind::Enum => info.variants.iter().any(|variant| {
                    variant
                        .fields
                        .iter()
                        .any(|field| contains_reference(program, field, visiting))
                }),
            };
            visiting.pop();
            result
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Loans
// ---------------------------------------------------------------------------

fn discover_loans(function: &MirFn) -> (Vec<Loan>, HashMap<(usize, usize), LoanId>) {
    let mut loans = Vec::new();
    let mut loan_at = HashMap::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (statement_index, statement) in block.statements.iter().enumerate() {
            let StatementKind::Assign(_, rvalue) = &statement.kind;
            if let Rvalue::Ref { mutable, place } = rvalue {
                let id = LoanId(loans.len() as u32);
                loans.push(Loan {
                    id,
                    place: place.clone(),
                    kind: if *mutable {
                        BorrowKind::Mutable
                    } else {
                        BorrowKind::Shared
                    },
                    origin: statement.span,
                });
                loan_at.insert((block_index, statement_index), id);
            }
        }
    }
    (loans, loan_at)
}

// ---------------------------------------------------------------------------
// Reference flow (which loans a local may hold)
// ---------------------------------------------------------------------------

fn reference_flow(
    program: &MirProgram,
    function: &MirFn,
    loan_at: &HashMap<(usize, usize), LoanId>,
    summaries: &[FnSummary],
) -> Vec<Option<RefMap>> {
    let block_count = function.blocks.len();
    let mut input: Vec<Option<RefMap>> = vec![None; block_count];
    input[0] = Some(initial_refs(program, function));
    let mut output: Vec<Option<RefMap>> = vec![None; block_count];
    let mut queue: VecDeque<BlockId> = VecDeque::from([BlockId(0)]);
    let mut iterations = 0usize;

    while let Some(block) = queue.pop_front() {
        iterations += 1;
        if iterations > MAX_ITERATIONS {
            break;
        }
        let Some(in_state) = input[block.0 as usize].clone() else {
            continue;
        };
        let mut out_state = in_state;
        for (statement_index, statement) in function.blocks[block.0 as usize]
            .statements
            .iter()
            .enumerate()
        {
            transfer_statement(
                block.0 as usize,
                statement_index,
                statement,
                &mut out_state,
                loan_at,
                summaries,
            );
        }
        if output[block.0 as usize].as_ref() == Some(&out_state) {
            continue;
        }
        for successor in successors(function, block) {
            let joined = match &input[successor.0 as usize] {
                Some(existing) => join_ref_maps(existing, &out_state),
                None => out_state.clone(),
            };
            if input[successor.0 as usize].as_ref() != Some(&joined) {
                input[successor.0 as usize] = Some(joined);
                queue.push_back(successor);
            }
        }
        output[block.0 as usize] = Some(out_state);
    }
    input
}

fn join_ref_maps(left: &RefMap, right: &RefMap) -> RefMap {
    let mut result = left.clone();
    for (local, loans) in right {
        result
            .entry(*local)
            .or_default()
            .extend(loans.iter().copied());
    }
    result
}

/// State at function entry: reference parameters hold symbolic loans.
fn initial_refs(program: &MirProgram, function: &MirFn) -> RefMap {
    let mut refs = HashMap::new();
    for index in reference_param_indices(program, function) {
        let param = function.params[index as usize];
        refs.insert(param, BTreeSet::from([LoanSource::Param(index)]));
    }
    refs
}

fn transfer_statement(
    block_index: usize,
    statement_index: usize,
    statement: &Statement,
    state: &mut RefMap,
    loan_at: &HashMap<(usize, usize), LoanId>,
    summaries: &[FnSummary],
) {
    let StatementKind::Assign(place, rvalue) = &statement.kind;
    let incoming = rvalue_refs(
        rvalue,
        state,
        loan_at,
        block_index,
        statement_index,
        summaries,
    );
    if place.projection.is_empty() {
        state.insert(place.local, incoming);
    } else {
        // A field write does not clear the loans of the other fields.
        state.entry(place.local).or_default().extend(incoming);
    }
}

fn rvalue_refs(
    rvalue: &Rvalue,
    state: &RefMap,
    loan_at: &HashMap<(usize, usize), LoanId>,
    block_index: usize,
    statement_index: usize,
    summaries: &[FnSummary],
) -> BTreeSet<LoanSource> {
    match rvalue {
        Rvalue::Ref { .. } => loan_at
            .get(&(block_index, statement_index))
            .map(|id| BTreeSet::from([LoanSource::Loan(*id)]))
            .unwrap_or_default(),
        Rvalue::Use(operand) => operand_refs(operand, state),
        Rvalue::Aggregate(_, operands) => operands
            .iter()
            .flat_map(|operand| operand_refs(operand, state))
            .collect(),
        Rvalue::Call { callee, args } => {
            // A returned reference may derive only from the parameters the
            // callee's summary lists. Without a summary (indirect call),
            // assume any argument may be returned.
            if let Operand::Const(ConstValue::Fn(id)) = callee
                && let Some(summary) = summaries.get(id.0 as usize)
            {
                summary
                    .returned_params
                    .iter()
                    .flat_map(|index| {
                        args.get(*index as usize)
                            .map(|arg| operand_refs(arg, state))
                            .unwrap_or_default()
                    })
                    .collect()
            } else {
                args.iter()
                    .flat_map(|arg| operand_refs(arg, state))
                    .collect()
            }
        }
        Rvalue::Binary(..) | Rvalue::Unary(..) | Rvalue::Discriminant(_) => BTreeSet::new(),
    }
}

fn operand_refs(operand: &Operand, state: &RefMap) -> BTreeSet<LoanSource> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => {
            state.get(&place.local).cloned().unwrap_or_default()
        }
        Operand::Const(_) => BTreeSet::new(),
    }
}

// ---------------------------------------------------------------------------
// Liveness
// ---------------------------------------------------------------------------

fn liveness(function: &MirFn) -> (Vec<BTreeSet<LocalId>>, Vec<BTreeSet<LocalId>>) {
    let block_count = function.blocks.len();
    let mut live_in: Vec<BTreeSet<LocalId>> = vec![BTreeSet::new(); block_count];
    let mut live_out: Vec<BTreeSet<LocalId>> = vec![BTreeSet::new(); block_count];

    let mut changed = true;
    let mut rounds = 0usize;
    while changed {
        changed = false;
        rounds += 1;
        if rounds > MAX_ITERATIONS {
            break;
        }
        for block_index in (0..block_count).rev() {
            let out: BTreeSet<LocalId> = successors(function, BlockId(block_index as u32))
                .iter()
                .flat_map(|successor| live_in[successor.0 as usize].iter().copied())
                .collect();
            let new_in = live_through_block(function, block_index, &out);
            if new_in != live_in[block_index] || out != live_out[block_index] {
                live_in[block_index] = new_in;
                live_out[block_index] = out;
                changed = true;
            }
        }
    }
    (live_in, live_out)
}

fn live_through_block(
    function: &MirFn,
    block_index: usize,
    live_out: &BTreeSet<LocalId>,
) -> BTreeSet<LocalId> {
    let block = &function.blocks[block_index];
    let mut live = live_out.clone();
    live.extend(terminator_uses(&block.terminator));
    for statement in block.statements.iter().rev() {
        let (uses, defs) = statement_uses_defs(statement);
        for def in defs {
            live.remove(&def);
        }
        live.extend(uses);
    }
    live
}

/// Live-before sets for each statement index and for the terminator (last).
fn live_before_block(
    function: &MirFn,
    block_index: usize,
    live_out: &BTreeSet<LocalId>,
) -> Vec<BTreeSet<LocalId>> {
    let block = &function.blocks[block_index];
    let mut result: Vec<BTreeSet<LocalId>> = vec![BTreeSet::new(); block.statements.len() + 1];
    let mut live = live_out.clone();
    live.extend(terminator_uses(&block.terminator));
    result[block.statements.len()] = live.clone();
    for (index, statement) in block.statements.iter().enumerate().rev() {
        let (uses, defs) = statement_uses_defs(statement);
        for def in defs {
            live.remove(&def);
        }
        live.extend(uses);
        result[index] = live.clone();
    }
    result
}

fn statement_uses_defs(statement: &Statement) -> (BTreeSet<LocalId>, BTreeSet<LocalId>) {
    let StatementKind::Assign(place, rvalue) = &statement.kind;
    let mut uses = BTreeSet::new();
    let mut defs = BTreeSet::new();
    if place.projection.is_empty() {
        defs.insert(place.local);
    } else {
        // The base local is read to compute a projected place.
        uses.insert(place.local);
    }
    for operand in operands(rvalue) {
        if let Operand::Copy(place) | Operand::Move(place) = operand {
            uses.insert(place.local);
        }
    }
    match rvalue {
        Rvalue::Ref { place, .. } | Rvalue::Discriminant(place) => {
            uses.insert(place.local);
        }
        _ => {}
    }
    (uses, defs)
}

fn terminator_uses(terminator: &Terminator) -> BTreeSet<LocalId> {
    match &terminator.kind {
        TerminatorKind::Return(Some(Operand::Copy(place) | Operand::Move(place))) => {
            BTreeSet::from([place.local])
        }
        TerminatorKind::Branch {
            cond: Operand::Copy(place) | Operand::Move(place),
            ..
        } => BTreeSet::from([place.local]),
        _ => BTreeSet::new(),
    }
}

// ---------------------------------------------------------------------------
// Checks
// ---------------------------------------------------------------------------

fn active_loans(live: &BTreeSet<LocalId>, references: &RefMap) -> BTreeSet<LoanId> {
    let mut active = BTreeSet::new();
    for local in live {
        if let Some(sources) = references.get(local) {
            for source in sources {
                if let LoanSource::Loan(id) = source {
                    active.insert(*id);
                }
            }
        }
    }
    active
}

fn check_statement_accesses(
    program: &MirProgram,
    function: &MirFn,
    loans: &[Loan],
    statement: &Statement,
    active: &BTreeSet<LoanId>,
    errors: &mut Vec<OwnershipError>,
) {
    let StatementKind::Assign(place, rvalue) = &statement.kind;
    let span = statement.span;

    if let Rvalue::Ref {
        mutable,
        place: borrowed,
    } = rvalue
    {
        let kind = if *mutable {
            BorrowKind::Mutable
        } else {
            BorrowKind::Shared
        };
        check_borrow(
            program, function, loans, borrowed, kind, span, active, errors,
        );
    }

    for operand in operands(rvalue) {
        if let Operand::Move(source) = operand
            && let Some(loan) = first_overlap(source, active, loans)
        {
            errors.push(error(
                function,
                "E0913",
                format!(
                    "cannot move out of `{}` because it is borrowed",
                    program.place_text(source)
                ),
                span,
                loan,
            ));
        }
    }

    check_write(program, function, loans, place, span, active, errors);
}

#[allow(clippy::too_many_arguments)]
fn check_borrow(
    program: &MirProgram,
    function: &MirFn,
    loans: &[Loan],
    borrowed: &Place,
    kind: BorrowKind,
    span: Span,
    active: &BTreeSet<LoanId>,
    errors: &mut Vec<OwnershipError>,
) {
    let mut conflict: Option<&Loan> = None;
    let mut code = "E0911";
    for loan_id in active {
        let loan = &loans[loan_id.0 as usize];
        if !overlaps(borrowed, &loan.place) {
            continue;
        }
        match (kind, loan.kind) {
            (BorrowKind::Shared, BorrowKind::Shared) => continue,
            (BorrowKind::Mutable, BorrowKind::Mutable) => {
                code = "E0912";
                conflict = Some(loan);
                break;
            }
            _ => {
                code = "E0911";
                conflict = Some(loan);
                break;
            }
        }
    }
    let Some(loan) = conflict else { return };
    let place = program.place_text(borrowed);
    let message = match (kind, loan.kind) {
        (BorrowKind::Mutable, BorrowKind::Mutable) => {
            format!("cannot borrow `{place}` as mutable more than once")
        }
        (BorrowKind::Mutable, BorrowKind::Shared) => {
            format!("cannot borrow `{place}` as mutable because it is also borrowed as shared")
        }
        (BorrowKind::Shared, BorrowKind::Mutable) => {
            format!("cannot borrow `{place}` as shared because it is mutably borrowed")
        }
        (BorrowKind::Shared, BorrowKind::Shared) => unreachable!("shared/shared is allowed"),
    };
    errors.push(error(function, code, message, span, loan));
}

fn check_write(
    program: &MirProgram,
    function: &MirFn,
    loans: &[Loan],
    place: &Place,
    span: Span,
    active: &BTreeSet<LoanId>,
    errors: &mut Vec<OwnershipError>,
) {
    let Some(loan) = first_overlap(place, active, loans) else {
        return;
    };
    let place_text = program.place_text(place);
    let (code, message) = match loan.kind {
        BorrowKind::Shared => (
            "E0914",
            format!("cannot assign to `{place_text}` because it is borrowed as shared"),
        ),
        BorrowKind::Mutable => (
            "E0911",
            format!("cannot assign to `{place_text}` because it is mutably borrowed"),
        ),
    };
    errors.push(error(function, code, message, span, loan));
}

fn first_overlap<'a>(
    place: &Place,
    active: &BTreeSet<LoanId>,
    loans: &'a [Loan],
) -> Option<&'a Loan> {
    active
        .iter()
        .map(|id| &loans[id.0 as usize])
        .find(|loan| overlaps(place, &loan.place))
}

fn error(
    function: &MirFn,
    code: &'static str,
    message: String,
    span: Span,
    loan: &Loan,
) -> OwnershipError {
    OwnershipError {
        code,
        message,
        file: function.file.clone(),
        span,
        related: vec![(loan.origin, "loan created here".to_string())],
    }
}

// ---------------------------------------------------------------------------
// Place overlap
// ---------------------------------------------------------------------------

/// Whether two places may denote overlapping memory.
///
/// Same root local is required. Projections are compared element-wise:
/// different field indices or different downcasts are disjoint; a shorter
/// projection overlaps its extensions; a field/downcast mix is conservatively
/// overlapping.
pub fn overlaps(left: &Place, right: &Place) -> bool {
    if left.local != right.local {
        return false;
    }
    let common = left.projection.len().min(right.projection.len());
    for index in 0..common {
        match (&left.projection[index], &right.projection[index]) {
            (Projection::Field(a), Projection::Field(b)) if a != b => return false,
            (Projection::Downcast(a), Projection::Downcast(b)) if a != b => return false,
            (Projection::Field(_), Projection::Downcast(_))
            | (Projection::Downcast(_), Projection::Field(_)) => return true,
            _ => {}
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn successors(function: &MirFn, block: BlockId) -> Vec<BlockId> {
    match &function.blocks[block.0 as usize].terminator.kind {
        TerminatorKind::Goto(target) => vec![*target],
        TerminatorKind::Branch {
            then_block,
            else_block,
            ..
        } => vec![*then_block, *else_block],
        _ => Vec::new(),
    }
}

fn operands(rvalue: &Rvalue) -> Vec<&Operand> {
    match rvalue {
        Rvalue::Use(operand) | Rvalue::Unary(_, operand) => vec![operand],
        Rvalue::Binary(_, lhs, rhs) => vec![lhs, rhs],
        Rvalue::Aggregate(_, operands) => operands.iter().collect(),
        Rvalue::Call { callee, args } => {
            let mut operands = vec![callee];
            operands.extend(args.iter());
            operands
        }
        Rvalue::Ref { .. } | Rvalue::Discriminant(_) => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::borrow_errors;

    fn place(local: u32, projection: Vec<Projection>) -> Place {
        Place {
            local: LocalId(local),
            projection,
        }
    }

    fn has_code(source: &str, code: &str) -> bool {
        borrow_errors(source).iter().any(|error| error.code == code)
    }

    // -- overlap rules -------------------------------------------------------

    #[test]
    fn overlap_same_place() {
        assert!(overlaps(&place(1, vec![]), &place(1, vec![])));
    }

    #[test]
    fn overlap_parent_and_child() {
        assert!(overlaps(
            &place(1, vec![]),
            &place(1, vec![Projection::Field(0)])
        ));
        assert!(overlaps(
            &place(1, vec![Projection::Field(0)]),
            &place(1, vec![])
        ));
    }

    #[test]
    fn overlap_disjoint_fields() {
        assert!(!overlaps(
            &place(1, vec![Projection::Field(0)]),
            &place(1, vec![Projection::Field(1)])
        ));
    }

    #[test]
    fn overlap_disjoint_variants() {
        assert!(!overlaps(
            &place(1, vec![Projection::Downcast(0)]),
            &place(1, vec![Projection::Downcast(1)])
        ));
    }

    #[test]
    fn overlap_different_locals() {
        assert!(!overlaps(&place(1, vec![]), &place(2, vec![])));
    }

    #[test]
    fn overlap_mixed_projection_is_conservative() {
        assert!(overlaps(
            &place(1, vec![Projection::Field(0)]),
            &place(1, vec![Projection::Downcast(0)])
        ));
    }

    // -- shared references -----------------------------------------------------

    #[test]
    fn single_shared_borrow_is_allowed() {
        assert!(
            borrow_errors("fn main() -> Int { let value = 10; let a = &value; a; 1 }").is_empty()
        );
    }

    #[test]
    fn multiple_shared_borrows_are_allowed() {
        assert!(
            borrow_errors(
                "fn main() -> Int { let value = 10; let a = &value; let b = &value; a; b; 1 }"
            )
            .is_empty()
        );
    }

    #[test]
    fn shared_borrow_of_struct_fields() {
        assert!(
            borrow_errors(
                "struct D { first: Int, second: Int } \
                 fn main() -> Int { let d = D { first: 1, second: 2 }; \
                                    let a = &d.first; let b = &d.second; a; b; 1 }"
            )
            .is_empty()
        );
    }

    // -- mutable references ------------------------------------------------------

    #[test]
    fn single_mutable_borrow_is_allowed() {
        assert!(
            borrow_errors("fn main() -> Int { let mut value = 10; let r = &mut value; r; 1 }")
                .is_empty()
        );
    }

    #[test]
    fn multiple_mutable_borrows_are_rejected() {
        assert!(has_code(
            "fn main() -> Int { let mut value = 10; let a = &mut value; let b = &mut value; a; b; 1 }",
            "E0912"
        ));
    }

    #[test]
    fn mutable_borrow_of_struct_field() {
        assert!(
            borrow_errors(
                "struct D { first: Int } \
                 fn main() -> Int { let mut d = D { first: 1 }; let r = &mut d.first; r; 1 }"
            )
            .is_empty()
        );
    }

    // -- conflicts ---------------------------------------------------------------

    #[test]
    fn shared_then_mutable_conflicts() {
        assert!(has_code(
            "fn main() -> Int { let mut value = 10; let a = &value; let b = &mut value; a; b; 1 }",
            "E0911"
        ));
    }

    #[test]
    fn mutable_then_shared_conflicts() {
        assert!(has_code(
            "fn main() -> Int { let mut value = 10; let a = &mut value; let b = &value; a; b; 1 }",
            "E0911"
        ));
    }

    #[test]
    fn mutation_during_shared_borrow_is_rejected() {
        assert!(has_code(
            "fn main() -> Int { let mut value = 10; let a = &value; value = 20; a; 1 }",
            "E0914"
        ));
    }

    #[test]
    fn move_during_shared_borrow_is_rejected() {
        assert!(has_code(
            "fn main() -> Int { let value = \"x\"; let a = &value; let moved = value; a; 1 }",
            "E0913"
        ));
    }

    #[test]
    fn move_during_mutable_borrow_is_rejected() {
        assert!(has_code(
            "fn main() -> Int { let mut value = \"x\"; let a = &mut value; let moved = value; a; 1 }",
            "E0913"
        ));
    }

    // -- place overlap in practice --------------------------------------------

    #[test]
    fn disjoint_fields_do_not_conflict() {
        assert!(
            borrow_errors(
                "struct D { first: Int, second: Int } \
                 fn main() -> Int { \
                     let mut d = D { first: 1, second: 2 }; \
                     let a = &d.first; \
                     d.second = 5; \
                     a; 1 }"
            )
            .is_empty()
        );
    }

    #[test]
    fn whole_struct_borrow_conflicts_with_field_write() {
        assert!(has_code(
            "struct D { first: Int, second: Int } \
             fn main() -> Int { \
                 let mut d = D { first: 1, second: 2 }; \
                 let a = &d; \
                 d.first = 5; \
                 a; 1 }",
            "E0914"
        ));
    }

    #[test]
    fn nested_field_borrow_conflicts_with_parent_write() {
        assert!(has_code(
            "struct Inner { v: Int } struct Outer { inner: Inner } \
             fn main() -> Int { \
                 let mut o = Outer { inner: Inner { v: 1 } }; \
                 let a = &o.inner.v; \
                 o.inner = Inner { v: 2 }; \
                 a; 1 }",
            "E0914"
        ));
    }

    // -- loan expiry -------------------------------------------------------------

    #[test]
    fn loans_expire_at_last_use() {
        // NLL-style: `a` is never used again, so its loan is not active when
        // `value` is mutably borrowed.
        assert!(
            borrow_errors(
                "fn main() -> Int { let mut value = 10; let a = &value; let b = &mut value; 1 }"
            )
            .is_empty()
        );
    }

    #[test]
    fn returned_reference_keeps_the_loan_alive() {
        assert!(has_code(
            "fn id(x: &Int) -> &Int { x } \
             fn main() -> Int { let mut value = 10; let a = id(&value); value = 20; a; 1 }",
            "E0914"
        ));
    }

    #[test]
    fn reference_parameters_do_not_conflict_internally() {
        // Documented limitation: no points-to analysis across calls.
        assert!(borrow_errors("fn f(a: &mut Int, b: &Int) -> Int { 1 }").is_empty());
    }
}

#[cfg(test)]
mod nll_and_summary_tests {
    use crate::test_support::borrow_errors;

    fn has_code(source: &str, code: &str) -> bool {
        borrow_errors(source).iter().any(|error| error.code == code)
    }

    // -- loan regions (NLL) ----------------------------------------------------

    #[test]
    fn loans_surviving_a_branch_conflict_after_it() {
        assert!(has_code(
            "fn main() -> Int { \
                 let mut value = 10; \
                 let a = &value; \
                 if true { a; }; \
                 value = 20; \
                 a; 1 }",
            "E0914"
        ));
    }

    #[test]
    fn loans_surviving_loop_backedges_conflict_after_the_loop() {
        assert!(has_code(
            "fn main() -> Int { \
                 let mut value = 10; \
                 let a = &value; \
                 while false { a; }; \
                 value = 20; \
                 a; 1 }",
            "E0914"
        ));
    }

    #[test]
    fn references_copied_between_locals_keep_the_loan() {
        assert!(has_code(
            "fn main() -> Int { \
                 let mut value = 10; \
                 let a = &value; \
                 let b = a; \
                 value = 20; \
                 b; 1 }",
            "E0914"
        ));
    }

    #[test]
    fn reassigned_reference_releases_the_old_loan() {
        assert!(
            borrow_errors(
                "fn main() -> Int { \
                     let mut value = 10; \
                     let other = 20; \
                     let mut a = &value; \
                     a = &other; \
                     value = 30; \
                     a; 1 }"
            )
            .is_empty()
        );
    }

    #[test]
    fn conditional_reference_propagation() {
        assert!(has_code(
            "fn main() -> Int { \
                 let mut value = 10; \
                 let other = 20; \
                 let mut a = &value; \
                 if true { a = &other; }; \
                 value = 30; \
                 a; 1 }",
            "E0914"
        ));
    }

    // -- interprocedural summaries ------------------------------------------------

    #[test]
    fn returned_reference_derives_from_the_right_parameter() {
        // `first` returns only its first parameter, so `y`'s loan is not
        // prolonged by `r`.
        assert!(
            borrow_errors(
                "fn first(a: &Int, b: &Int) -> &Int { a } \
                 fn main() -> Int { \
                     let mut y = 2; \
                     let x = 1; \
                     let r = first(&x, &y); \
                     y = 3; \
                     r; 1 }"
            )
            .is_empty()
        );
    }

    #[test]
    fn returned_reference_from_second_parameter_keeps_that_loan() {
        assert!(has_code(
            "fn second(a: &Int, b: &Int) -> &Int { b } \
             fn main() -> Int { \
                 let mut y = 2; \
                 let x = 1; \
                 let r = second(&x, &y); \
                 y = 3; \
                 r; 1 }",
            "E0914"
        ));
    }

    #[test]
    fn returning_reference_to_local_is_rejected() {
        assert!(has_code("fn bad(x: Int) -> &Int { &x }", "E0915"));
        assert!(has_code("fn bad() -> &Int { let y = 1; &y }", "E0915"));
    }

    #[test]
    fn returning_a_parameter_reference_is_allowed() {
        assert!(borrow_errors("fn id(x: &Int) -> &Int { x }").is_empty());
    }

    #[test]
    fn aliasing_arguments_are_rejected() {
        assert!(has_code(
            "fn both(a: &mut Int, b: &Int) -> Int { 1 } \
             fn main() -> Int { let mut x = 1; both(&mut x, &x) }",
            "E0911"
        ));
    }

    #[test]
    fn recursive_summary_converges() {
        // Both parameters flow through the recursion; the summary is the
        // fixed point union.
        assert!(
            borrow_errors(
                "fn choose(n: Int, a: &Int, b: &Int) -> &Int { \
                     if n == 0 { a } else { choose(n - 1, b, a) } }"
            )
            .is_empty()
        );
    }
}
