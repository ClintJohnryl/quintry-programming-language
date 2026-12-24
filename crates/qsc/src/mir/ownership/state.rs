//! Ownership state: move paths, the availability lattice, and per-block
//! states.
//!
//! A [`MovePath`] is a place prefix (local + projections) that the analysis
//! tracks. All paths mentioned anywhere in a function are collected up front;
//! states are vectors over that fixed table, which makes joining and cloning
//! cheap and deterministic.

use std::collections::HashMap;

use crate::mir::{LocalId, MirFn, Projection, Rvalue, StatementKind, TerminatorKind};

/// A tracked place prefix.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct MovePath {
    pub local: LocalId,
    pub projection: Vec<Projection>,
}

/// Availability of a move path. `Partial` is never stored: it is produced by
/// queries when a descendant is unavailable but the path itself is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Availability {
    Available,
    Moved,
    /// The join of different states (maybe moved, maybe uninitialized).
    Maybe,
    Uninitialized,
    /// Returned by queries only: the path itself is available but a
    /// descendant is not.
    Partial,
}

impl Availability {
    pub fn join(self, other: Availability) -> Availability {
        if self == other {
            self
        } else {
            Availability::Maybe
        }
    }

    pub fn is_unavailable(self) -> bool {
        !matches!(self, Availability::Available)
    }
}

/// All move paths of one function, indexed deterministically.
pub struct PathTable {
    pub paths: Vec<MovePath>,
    index: HashMap<MovePath, usize>,
    parent: Vec<Option<usize>>,
    descendants: Vec<Vec<usize>>,
}

impl PathTable {
    pub fn build(function: &MirFn) -> Self {
        let mut paths: Vec<MovePath> = Vec::new();
        for local in 0..function.locals.len() {
            paths.push(MovePath {
                local: LocalId(local as u32),
                projection: Vec::new(),
            });
        }
        for block in &function.blocks {
            for statement in &block.statements {
                if let StatementKind::Print { value, .. } = &statement.kind {
                    if let crate::mir::Operand::Copy(place) | crate::mir::Operand::Move(place) =
                        value
                    {
                        collect_place(&mut paths, place);
                    }
                    continue;
                }
                let StatementKind::Assign(place, rvalue) = &statement.kind else {
                    unreachable!("print handled above")
                };
                collect_place(&mut paths, place);
                match rvalue {
                    Rvalue::Use(operand) | Rvalue::Unary(_, operand) | Rvalue::ToText(operand) => {
                        if let crate::mir::Operand::Copy(place) | crate::mir::Operand::Move(place) =
                            operand
                        {
                            collect_place(&mut paths, place);
                        }
                    }
                    Rvalue::Binary(_, lhs, rhs) => {
                        for operand in [lhs, rhs] {
                            if let crate::mir::Operand::Copy(place)
                            | crate::mir::Operand::Move(place) = operand
                            {
                                collect_place(&mut paths, place);
                            }
                        }
                    }
                    Rvalue::Aggregate(_, operands) => {
                        for operand in operands {
                            if let crate::mir::Operand::Copy(place)
                            | crate::mir::Operand::Move(place) = operand
                            {
                                collect_place(&mut paths, place);
                            }
                        }
                    }
                    Rvalue::Call { callee, args } => {
                        if let crate::mir::Operand::Copy(place) | crate::mir::Operand::Move(place) =
                            callee
                        {
                            collect_place(&mut paths, place);
                        }
                        for arg in args {
                            if let crate::mir::Operand::Copy(place)
                            | crate::mir::Operand::Move(place) = arg
                            {
                                collect_place(&mut paths, place);
                            }
                        }
                    }
                    Rvalue::Discriminant(place) => collect_place(&mut paths, place),
                    Rvalue::Input => {}
                    Rvalue::Ref { place, .. } => collect_place(&mut paths, place),
                }
            }
            match &block.terminator.kind {
                TerminatorKind::Return(Some(crate::mir::Operand::Copy(place)))
                | TerminatorKind::Return(Some(crate::mir::Operand::Move(place)))
                | TerminatorKind::Branch {
                    cond: crate::mir::Operand::Copy(place),
                    ..
                }
                | TerminatorKind::Branch {
                    cond: crate::mir::Operand::Move(place),
                    ..
                } => collect_place(&mut paths, place),
                _ => {}
            }
        }

        paths.sort_by(|a, b| (a.local, &a.projection).cmp(&(b.local, &b.projection)));
        paths.dedup();

        let index: HashMap<MovePath, usize> = paths
            .iter()
            .cloned()
            .enumerate()
            .map(|(position, path)| (path, position))
            .collect();

        let mut parent = Vec::with_capacity(paths.len());
        let mut descendants = vec![Vec::new(); paths.len()];
        for path in &paths {
            let mut ancestor = None;
            for length in (0..path.projection.len()).rev() {
                let prefix = MovePath {
                    local: path.local,
                    projection: path.projection[..length].to_vec(),
                };
                if let Some(&position) = index.get(&prefix) {
                    ancestor = Some(position);
                    break;
                }
            }
            parent.push(ancestor);
        }
        for (position, path) in paths.iter().enumerate() {
            for (other_position, other) in paths.iter().enumerate() {
                if position != other_position && is_prefix(path, other) {
                    descendants[position].push(other_position);
                }
            }
        }

        PathTable {
            paths,
            index,
            parent,
            descendants,
        }
    }

    pub fn index_of(&self, path: &MovePath) -> Option<usize> {
        self.index.get(path).copied()
    }

    pub fn parent(&self, index: usize) -> Option<usize> {
        self.parent[index]
    }

    pub fn descendants(&self, index: usize) -> &[usize] {
        &self.descendants[index]
    }
}

fn collect_place(paths: &mut Vec<MovePath>, place: &crate::mir::Place) {
    for length in 0..=place.projection.len() {
        paths.push(MovePath {
            local: place.local,
            projection: place.projection[..length].to_vec(),
        });
    }
}

fn is_prefix(prefix: &MovePath, path: &MovePath) -> bool {
    prefix.local == path.local
        && prefix.projection.len() <= path.projection.len()
        && path.projection.starts_with(&prefix.projection)
}

/// A per-block ownership state. `None` entries mean the path has no
/// information yet (unreachable predecessor join identity).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct State {
    entries: Vec<Option<Availability>>,
}

impl State {
    pub fn new(path_count: usize) -> Self {
        State {
            entries: vec![None; path_count],
        }
    }

    /// Initial state: parameters are available, everything else is
    /// uninitialized.
    pub fn initial(function: &MirFn, paths: &PathTable) -> Self {
        let mut state = State::new(paths.paths.len());
        for (index, path) in paths.paths.iter().enumerate() {
            if path.projection.is_empty() {
                state.entries[index] = Some(if function.params.contains(&path.local) {
                    Availability::Available
                } else {
                    Availability::Uninitialized
                });
            }
        }
        state
    }

    pub fn join(&self, other: &State) -> State {
        let entries = self
            .entries
            .iter()
            .zip(&other.entries)
            .map(|(left, right)| match (left, right) {
                (Some(left), Some(right)) => Some(left.join(*right)),
                (Some(value), None) | (None, Some(value)) => Some(*value),
                (None, None) => None,
            })
            .collect();
        State { entries }
    }

    /// Availability of a path, looking at the nearest tracked prefix and then
    /// at descendants (for partial moves).
    pub fn query(&self, index: usize, paths: &PathTable) -> Availability {
        let mut current = Some(index);
        let mut base = Availability::Available;
        while let Some(position) = current {
            if let Some(entry) = self.entries[position] {
                base = entry;
                break;
            }
            current = paths.parent(position);
        }
        match base {
            Availability::Available => {
                let partially_moved = paths.descendants(index).iter().any(|&descendant| {
                    self.entries[descendant].is_some_and(Availability::is_unavailable)
                });
                if partially_moved {
                    Availability::Partial
                } else {
                    Availability::Available
                }
            }
            other => other,
        }
    }

    /// Marks a path and all its descendants as moved.
    pub fn mark_moved(&mut self, index: usize, paths: &PathTable) {
        self.entries[index] = Some(Availability::Moved);
        for &descendant in paths.descendants(index) {
            self.entries[descendant] = Some(Availability::Moved);
        }
    }

    /// Marks a path and all its descendants as available.
    pub fn mark_available(&mut self, index: usize, paths: &PathTable) {
        self.entries[index] = Some(Availability::Available);
        for &descendant in paths.descendants(index) {
            self.entries[descendant] = Some(Availability::Available);
        }
    }
}
