//! Forward may-analysis of ownership over the MIR control-flow graph.
//!
//! For every tracked move path the analysis tracks whether it is available,
//! moved, uninitialized, or a join of those (`Maybe`). The fixed point is
//! computed first; diagnostics are then produced by replaying each reachable
//! block with its final input state, so error reporting can never influence
//! the analysis result.

use std::collections::VecDeque;

use crate::diag::Span;
use crate::mir::layout;
use crate::mir::{
    BlockId, FnId, MirFn, MirProgram, Operand, Place, Rvalue, Statement, StatementKind, Terminator,
    TerminatorKind,
};

use super::OwnershipError;
use super::state::{Availability, MovePath, PathTable, State};

/// Safety valve: the lattice has finite height, so ordinary programs converge
/// quickly; this only guards against pathological inputs.
const MAX_ITERATIONS: usize = 100_000;

/// Runs ownership analysis over every function of a validated program.
pub fn check_ownership(program: &MirProgram) -> Vec<OwnershipError> {
    let mut errors = Vec::new();
    for (index, function) in program.functions.iter().enumerate() {
        errors.extend(analyze_function(program, function, FnId(index as u32)));
    }
    errors
}

fn analyze_function(program: &MirProgram, function: &MirFn, _fn_id: FnId) -> Vec<OwnershipError> {
    let paths = PathTable::build(function);
    let block_count = function.blocks.len();
    let mut input: Vec<Option<State>> = vec![None; block_count];
    let mut output: Vec<Option<State>> = vec![None; block_count];
    input[0] = Some(State::initial(function, &paths));

    let mut queue = VecDeque::new();
    queue.push_back(BlockId(0));
    let mut iterations = 0usize;
    while let Some(block) = queue.pop_front() {
        iterations += 1;
        if iterations > MAX_ITERATIONS {
            return vec![OwnershipError {
                code: "E0905",
                message: "ownership analysis did not converge".to_string(),
                file: function.file.clone(),
                span: function.span,
                related: Vec::new(),
            }];
        }
        let Some(in_state) = input[block.0 as usize].clone() else {
            continue;
        };
        let out_state = transfer_block(function, &paths, &in_state, block);
        if output[block.0 as usize].as_ref() == Some(&out_state) {
            continue;
        }
        for successor in successors(function, block) {
            let joined = match &input[successor.0 as usize] {
                Some(existing) => existing.join(&out_state),
                None => out_state.clone(),
            };
            if input[successor.0 as usize].as_ref() != Some(&joined) {
                input[successor.0 as usize] = Some(joined);
                queue.push_back(successor);
            }
        }
        output[block.0 as usize] = Some(out_state);
    }

    let move_sites = collect_move_sites(function);

    let mut errors = Vec::new();
    for block_index in 0..block_count {
        let Some(mut state) = input[block_index].clone() else {
            continue;
        };
        let block = &function.blocks[block_index];
        for statement in &block.statements {
            check_statement(
                program,
                function,
                &paths,
                &state,
                statement,
                &move_sites,
                &mut errors,
            );
            transfer_statement(&paths, &mut state, statement);
        }
        check_terminator(
            program,
            function,
            &paths,
            &state,
            &block.terminator,
            &move_sites,
            &mut errors,
        );
    }
    errors
}

// ---------------------------------------------------------------------------
// Transfer functions
// ---------------------------------------------------------------------------

fn transfer_block(function: &MirFn, paths: &PathTable, state: &State, block: BlockId) -> State {
    let mut state = state.clone();
    let block = &function.blocks[block.0 as usize];
    for statement in &block.statements {
        transfer_statement(paths, &mut state, statement);
    }
    transfer_terminator(paths, &mut state, &block.terminator);
    state
}

fn transfer_statement(paths: &PathTable, state: &mut State, statement: &Statement) {
    let StatementKind::Assign(place, rvalue) = &statement.kind else {
        // `print` only reads a `Copy` scalar: no move-path changes.
        return;
    };
    // Moves happen before the destination is reinitialized.
    for operand in operand_list(rvalue) {
        if let Operand::Move(source) = operand
            && let Some(index) = path_index(paths, source)
        {
            state.mark_moved(index, paths);
        }
    }
    if let Some(index) = path_index(paths, place) {
        state.mark_available(index, paths);
    }
}

fn transfer_terminator(paths: &PathTable, state: &mut State, terminator: &Terminator) {
    let operand = match &terminator.kind {
        TerminatorKind::Return(Some(operand)) => Some(operand),
        TerminatorKind::Branch { cond, .. } => Some(cond),
        _ => None,
    };
    if let Some(Operand::Move(source)) = operand
        && let Some(index) = path_index(paths, source)
    {
        state.mark_moved(index, paths);
    }
}

fn operand_list(rvalue: &Rvalue) -> Vec<&Operand> {
    match rvalue {
        Rvalue::Use(operand) | Rvalue::Unary(_, operand) | Rvalue::ToText(operand) => vec![operand],
        Rvalue::Binary(_, lhs, rhs) => vec![lhs, rhs],
        Rvalue::Aggregate(_, operands) => operands.iter().collect(),
        Rvalue::Call { callee, args } => {
            let mut operands = vec![callee];
            operands.extend(args.iter());
            operands
        }
        Rvalue::Discriminant(_) | Rvalue::Ref { .. } | Rvalue::Input => Vec::new(),
    }
}

fn path_index(paths: &PathTable, place: &Place) -> Option<usize> {
    paths.index_of(&MovePath {
        local: place.local,
        projection: place.projection.clone(),
    })
}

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

// ---------------------------------------------------------------------------
// Checks (replayed after the fixed point)
// ---------------------------------------------------------------------------

struct MoveSite {
    path: MovePath,
    span: Span,
}

fn collect_move_sites(function: &MirFn) -> Vec<MoveSite> {
    let mut sites = Vec::new();
    let mut record = |operand: &Operand, span: Span| {
        if let Operand::Move(place) = operand {
            sites.push(MoveSite {
                path: MovePath {
                    local: place.local,
                    projection: place.projection.clone(),
                },
                span,
            });
        }
    };
    for block in &function.blocks {
        for statement in &block.statements {
            match &statement.kind {
                StatementKind::Assign(_, rvalue) => {
                    for operand in operand_list(rvalue) {
                        record(operand, statement.span);
                    }
                }
                StatementKind::Print { value, .. } => record(value, statement.span),
            }
        }
        match &block.terminator.kind {
            TerminatorKind::Return(Some(operand)) => record(operand, block.terminator.span),
            TerminatorKind::Branch { cond, .. } => record(cond, block.terminator.span),
            _ => {}
        }
    }
    sites
}

fn place_type(
    program: &MirProgram,
    function: &MirFn,
    place: &Place,
) -> Option<crate::mir::MirType> {
    let base = &function.locals.get(place.local.0 as usize)?.ty;
    layout::project_type(program, base, &place.projection)
        .ok()
        .map(|(ty, _)| ty)
}

#[allow(clippy::too_many_arguments)]
fn check_place_read(
    program: &MirProgram,
    function: &MirFn,
    paths: &PathTable,
    state: &State,
    place: &Place,
    span: Span,
    move_sites: &[MoveSite],
    errors: &mut Vec<OwnershipError>,
) {
    let Some(index) = path_index(paths, place) else {
        return;
    };
    let copy = place_type(program, function, place)
        .as_ref()
        .is_some_and(|ty| super::is_copy(&program.adts, ty));
    let availability = state.query(index, paths);
    let rendered = program.place_text(place);
    let (code, message) = match availability {
        Availability::Available => return,
        Availability::Moved => ("E0901", format!("use of moved value `{rendered}`")),
        Availability::Maybe => ("E0901", format!("use of possibly moved value `{rendered}`")),
        Availability::Uninitialized => {
            ("E0904", format!("use of uninitialized value `{rendered}`"))
        }
        Availability::Partial => {
            if copy {
                // Reading a Copy field is fine: only a sibling moved.
                return;
            }
            (
                "E0903",
                format!("use of partially moved value `{rendered}`"),
            )
        }
    };
    errors.push(OwnershipError {
        code,
        message,
        file: function.file.clone(),
        span,
        related: related_moves(place, span, move_sites),
    });
}

fn check_statement(
    program: &MirProgram,
    function: &MirFn,
    paths: &PathTable,
    state: &State,
    statement: &Statement,
    move_sites: &[MoveSite],
    errors: &mut Vec<OwnershipError>,
) {
    let StatementKind::Assign(place, rvalue) = &statement.kind else {
        // `print` has no destination and moves nothing.
        return;
    };
    let span = statement.span;

    // Reinitializing a field of a partially moved aggregate is fine, but
    // writing inside a wholly moved (or uninitialized) one is not.
    if let Some(index) = path_index(paths, place) {
        let mut current = paths.parent(index);
        while let Some(ancestor) = current {
            let availability = state.query(ancestor, paths);
            if matches!(
                availability,
                Availability::Moved | Availability::Maybe | Availability::Uninitialized
            ) {
                errors.push(OwnershipError {
                    code: "E0902",
                    message: format!(
                        "cannot assign to `{}`: the value it belongs to is unavailable",
                        program.place_text(place)
                    ),
                    file: function.file.clone(),
                    span,
                    related: related_moves(place, span, move_sites),
                });
                break;
            }
            current = paths.parent(ancestor);
        }
    }

    if let Rvalue::Discriminant(inner) = rvalue {
        check_place_read(
            program, function, paths, state, inner, span, move_sites, errors,
        );
    }

    // Borrowing reads the place: it must be available.
    if let Rvalue::Ref {
        place: borrowed, ..
    } = rvalue
    {
        check_place_read(
            program, function, paths, state, borrowed, span, move_sites, errors,
        );
    }

    for operand in operand_list(rvalue) {
        match operand {
            Operand::Copy(source) => check_place_read(
                program, function, paths, state, source, span, move_sites, errors,
            ),
            Operand::Move(source) => check_place_read(
                program, function, paths, state, source, span, move_sites, errors,
            ),
            Operand::Const(_) => {}
        }
    }
}

fn check_terminator(
    program: &MirProgram,
    function: &MirFn,
    paths: &PathTable,
    state: &State,
    terminator: &Terminator,
    move_sites: &[MoveSite],
    errors: &mut Vec<OwnershipError>,
) {
    let span = terminator.span;
    match &terminator.kind {
        TerminatorKind::Return(Some(operand)) | TerminatorKind::Branch { cond: operand, .. } => {
            match operand {
                Operand::Copy(source) => check_place_read(
                    program, function, paths, state, source, span, move_sites, errors,
                ),
                Operand::Move(source) => check_place_read(
                    program, function, paths, state, source, span, move_sites, errors,
                ),
                Operand::Const(_) => {}
            }
        }
        _ => {}
    }
}

fn related_moves(place: &Place, current: Span, move_sites: &[MoveSite]) -> Vec<(Span, String)> {
    let target = MovePath {
        local: place.local,
        projection: place.projection.clone(),
    };
    let mut related: Vec<(Span, String)> = Vec::new();
    for site in move_sites {
        if site.path.local != target.local || site.span == current {
            continue;
        }
        let overlaps = site.path.projection.starts_with(&target.projection)
            || target.projection.starts_with(&site.path.projection);
        if overlaps && !related.iter().any(|(span, _)| *span == site.span) {
            related.push((site.span, "value moved here".to_string()));
        }
    }
    related.truncate(4);
    related
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::{lower_to_mir, ownership_errors};

    fn codes(source: &str) -> Vec<&'static str> {
        ownership_errors(source)
            .into_iter()
            .map(|error| error.code)
            .collect()
    }

    #[test]
    fn copy_values_can_be_used_repeatedly() {
        assert!(ownership_errors("fn main() -> Int { let x = 1; let y = x; x + y }").is_empty());
    }

    #[test]
    fn copy_aggregates_can_be_used_repeatedly() {
        assert!(
            ownership_errors(
                "struct P { x: Int } fn main() -> Int { let p = P { x: 1 }; let q = p; p.x + q.x }"
            )
            .is_empty()
        );
    }

    #[test]
    fn use_after_move_is_rejected() {
        let errors = ownership_errors("fn main() -> Int { let a = \"x\"; let b = a; a; 1 }");
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code, "E0901");
        assert!(
            !errors[0].related.is_empty(),
            "must point at the original move"
        );
    }

    #[test]
    fn move_from_moved_place_is_rejected() {
        let errors =
            ownership_errors("fn main() -> Int { let a = \"x\"; let b = a; let c = a; 1 }");
        assert!(
            errors.iter().any(|error| error.code == "E0901"),
            "{errors:?}"
        );
    }

    #[test]
    fn assignment_into_moved_aggregate_is_rejected() {
        let errors = ownership_errors(
            "struct D { first: Int, second: Text } \
             fn main() -> Int { \
                 let mut d = D { first: 1, second: \"x\" }; \
                 let e = d; \
                 d.first = 2; \
                 1 }",
        );
        assert!(
            errors.iter().any(|error| error.code == "E0902"),
            "{errors:?}"
        );
    }

    #[test]
    fn reassignment_restores_ownership() {
        assert!(
            ownership_errors("fn main() -> Int { let mut a = \"x\"; let b = a; a = \"y\"; a; 1 }")
                .is_empty()
        );
    }

    #[test]
    fn partial_moves_keep_other_fields_usable() {
        assert!(
            ownership_errors(
                "struct D { first: Int, second: Text } \
                 fn main() -> Int { let d = D { first: 1, second: \"x\" }; let s = d.second; d.first }"
            )
            .is_empty()
        );
        let errors = ownership_errors(
            "struct D { first: Int, second: Text } \
             fn main() -> Int { let d = D { first: 1, second: \"x\" }; let s = d.second; d; 1 }",
        );
        assert!(
            errors.iter().any(|error| error.code == "E0903"),
            "{errors:?}"
        );
    }

    #[test]
    fn reinitializing_a_moved_field_restores_the_aggregate() {
        assert!(
            ownership_errors(
                "struct D { first: Int, second: Text } \
                 fn main() -> Int { \
                     let mut d = D { first: 1, second: \"x\" }; \
                     let s = d.second; \
                     d.second = \"y\"; \
                     d.first }"
            )
            .is_empty()
        );
    }

    #[test]
    fn moves_in_one_branch_produce_maybe_moved_at_the_join() {
        assert_eq!(
            codes("fn main() -> Int { let a = \"x\"; if true { let b = a; }; a; 1 }"),
            vec!["E0901"]
        );
    }

    #[test]
    fn moves_in_both_branches_are_moved_at_the_join() {
        assert_eq!(
            codes(
                "fn main() -> Int { let a = \"x\"; if true { let b = a; } else { let c = a; }; a; 1 }"
            ),
            vec!["E0901"]
        );
    }

    #[test]
    fn loop_carried_moves_are_detected() {
        assert!(
            codes("fn main() -> Int { let a = \"x\"; while false { let b = a; }; a; 1 }")
                .contains(&"E0901")
        );
    }

    #[test]
    fn loop_with_reinitialization_converges_to_available() {
        assert!(
            ownership_errors(
                "fn main() -> Int { \
                     let mut a = \"x\"; \
                     while false { let b = a; a = \"y\"; }; \
                     a; 1 }"
            )
            .is_empty()
        );
    }

    #[test]
    fn moving_a_function_argument_then_using_it_is_rejected() {
        assert_eq!(
            codes(
                "fn consume(t: Text) -> Int { 1 } \
                 fn main() -> Int { let a = \"x\"; consume(a); a; 1 }"
            ),
            vec!["E0901"]
        );
    }

    #[test]
    fn nested_field_moves_mark_ancestors_partial() {
        let errors = ownership_errors(
            "struct Inner { v: Text } struct Outer { inner: Inner } \
             fn main() -> Int { \
                 let o = Outer { inner: Inner { v: \"x\" } }; \
                 let t = o.inner.v; \
                 o.inner; \
                 1 }",
        );
        assert!(
            errors.iter().any(|error| error.code == "E0903"),
            "{errors:?}"
        );
    }

    #[test]
    fn recursive_calls_are_clean() {
        assert!(
            ownership_errors(
                "fn fib(n: Int) -> Int { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } } \
                 fn main() -> Int { fib(5) }"
            )
            .is_empty()
        );
    }

    #[test]
    fn returning_owned_values_is_clean() {
        assert!(
            ownership_errors("fn make() -> Text { \"x\" } fn main() -> Int { let a = make(); 1 }")
                .is_empty()
        );
    }

    #[test]
    fn uninitialized_read_is_rejected() {
        let mut program = lower_to_mir("fn main() -> Int { 1 }");
        // Drop every statement so `_0` is read without being assigned.
        program.functions[0].blocks[0].statements.clear();
        let errors = check_ownership(&program);
        assert!(
            errors.iter().any(|error| error.code == "E0904"),
            "{errors:?}"
        );
    }
}
