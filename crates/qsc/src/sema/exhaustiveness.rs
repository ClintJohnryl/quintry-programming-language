//! Exhaustiveness and usefulness checking for `match` patterns.
//!
//! Implements the pattern-matrix usefulness algorithm (Maranget, "Warnings for
//! pattern matching", 2007) over the pattern language Quintry supports:
//! wildcards/bindings, `Bool` literals, `Int` literals, enum variants, and
//! tuples.
//!
//! Completeness facts:
//! - `Bool` is complete when both `true` and `false` appear.
//! - An enum is complete when every variant appears.
//! - A tuple type has a single constructor.
//! - `Int` is infinite, so only a wildcard can make an `Int` column
//!   exhaustive.

use std::collections::HashMap;

use crate::hir::DefId;

/// A pattern in a form suitable for the matrix algorithm.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Pat {
    Wild,
    Bool(bool),
    Int(i64),
    Variant {
        def: DefId,
        index: u32,
        args: Vec<Pat>,
    },
    Tuple(Vec<Pat>),
}

impl Pat {
    pub fn arity(&self) -> usize {
        match self {
            Pat::Wild | Pat::Bool(_) | Pat::Int(_) => 0,
            Pat::Variant { args, .. } => args.len(),
            Pat::Tuple(items) => items.len(),
        }
    }

    fn args(&self) -> Vec<Pat> {
        match self {
            Pat::Variant { args, .. } => args.clone(),
            Pat::Tuple(items) => items.clone(),
            _ => Vec::new(),
        }
    }
}

/// Metadata needed to decide constructor completeness.
#[derive(Clone, Debug)]
pub struct CtorInfo<'a> {
    /// Enum definition → arity of each variant, in declaration order.
    pub enums: &'a HashMap<DefId, Vec<usize>>,
}

/// Returns a witness (one pattern per column) that is not covered by
/// `matrix`, or `None` if `v` is not useful (i.e. every case it describes is
/// already covered).
pub fn is_useful(matrix: &[Vec<Pat>], v: &[Pat], info: &CtorInfo<'_>) -> Option<Vec<Pat>> {
    let Some((first, rest)) = v.split_first() else {
        return if matrix.is_empty() {
            Some(Vec::new())
        } else {
            None
        };
    };
    if matrix.is_empty() {
        return Some(v.to_vec());
    }

    match first {
        Pat::Wild => {
            let kind = column_kind(matrix);
            let present = head_constructors(matrix);
            if is_complete(&present, &kind, info) {
                for ctor in all_constructors(&kind, info) {
                    let specialized = specialize(matrix, &ctor);
                    let mut candidate = wild_args(&ctor);
                    candidate.extend_from_slice(rest);
                    if let Some(witness) = is_useful(&specialized, &candidate, info) {
                        return Some(reconstruct(&ctor, &witness));
                    }
                }
                None
            } else {
                let witness = is_useful(&default(matrix), rest, info)?;
                let missing = first_missing(&present, &kind, info);
                let mut result = vec![missing];
                result.extend(witness);
                Some(result)
            }
        }
        ctor => {
            let specialized = specialize(matrix, ctor);
            let mut candidate = ctor.args();
            candidate.extend_from_slice(rest);
            let witness = is_useful(&specialized, &candidate, info)?;
            Some(reconstruct(ctor, &witness))
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ColumnKind {
    Bool,
    Int,
    Enum(DefId),
    Tuple(usize),
    /// No constructor information (all wildcards or ill-typed input).
    Unknown,
}

fn column_kind(matrix: &[Vec<Pat>]) -> ColumnKind {
    for row in matrix {
        match row.first() {
            Some(Pat::Bool(_)) => return ColumnKind::Bool,
            Some(Pat::Int(_)) => return ColumnKind::Int,
            Some(Pat::Variant { def, .. }) => return ColumnKind::Enum(*def),
            Some(Pat::Tuple(items)) => return ColumnKind::Tuple(items.len()),
            _ => {}
        }
    }
    ColumnKind::Unknown
}

/// Constructors of the first column, ignoring wildcard rows.
fn head_constructors(matrix: &[Vec<Pat>]) -> Vec<Pat> {
    let mut ctors = Vec::new();
    for row in matrix {
        let Some(first) = row.first() else { continue };
        let normalized = match first {
            Pat::Wild => continue,
            Pat::Bool(value) => Pat::Bool(*value),
            Pat::Int(value) => Pat::Int(*value),
            Pat::Variant { def, index, .. } => Pat::Variant {
                def: *def,
                index: *index,
                args: Vec::new(),
            },
            Pat::Tuple(items) => Pat::Tuple(vec![Pat::Wild; items.len()]),
        };
        if !ctors.contains(&normalized) {
            ctors.push(normalized);
        }
    }
    ctors
}

fn is_complete(present: &[Pat], kind: &ColumnKind, info: &CtorInfo<'_>) -> bool {
    match kind {
        ColumnKind::Bool => {
            present.contains(&Pat::Bool(true)) && present.contains(&Pat::Bool(false))
        }
        ColumnKind::Enum(def) => {
            let Some(arities) = info.enums.get(def) else {
                return false;
            };
            (0..arities.len() as u32).all(|index| {
                present
                    .iter()
                    .any(|ctor| matches!(ctor, Pat::Variant { index: i, .. } if *i == index))
            })
        }
        ColumnKind::Tuple(_) => present.iter().any(|ctor| matches!(ctor, Pat::Tuple(_))),
        ColumnKind::Int | ColumnKind::Unknown => false,
    }
}

fn all_constructors(kind: &ColumnKind, info: &CtorInfo<'_>) -> Vec<Pat> {
    match kind {
        ColumnKind::Bool => vec![Pat::Bool(true), Pat::Bool(false)],
        ColumnKind::Enum(def) => info
            .enums
            .get(def)
            .map(|arities| {
                arities
                    .iter()
                    .enumerate()
                    .map(|(index, arity)| Pat::Variant {
                        def: *def,
                        index: index as u32,
                        args: vec![Pat::Wild; *arity],
                    })
                    .collect()
            })
            .unwrap_or_default(),
        ColumnKind::Tuple(arity) => vec![Pat::Tuple(vec![Pat::Wild; *arity])],
        ColumnKind::Int | ColumnKind::Unknown => Vec::new(),
    }
}

fn first_missing(present: &[Pat], kind: &ColumnKind, info: &CtorInfo<'_>) -> Pat {
    match kind {
        ColumnKind::Bool => {
            if present.contains(&Pat::Bool(true)) {
                Pat::Bool(false)
            } else {
                Pat::Bool(true)
            }
        }
        ColumnKind::Enum(def) => {
            let arities = info.enums.get(def).cloned().unwrap_or_default();
            for (index, arity) in arities.iter().enumerate() {
                let covered = present.iter().any(
                    |ctor| matches!(ctor, Pat::Variant { index: i, .. } if *i == index as u32),
                );
                if !covered {
                    return Pat::Variant {
                        def: *def,
                        index: index as u32,
                        args: vec![Pat::Wild; *arity],
                    };
                }
            }
            Pat::Wild
        }
        ColumnKind::Tuple(arity) => Pat::Tuple(vec![Pat::Wild; *arity]),
        ColumnKind::Int | ColumnKind::Unknown => Pat::Wild,
    }
}

fn same_constructor(a: &Pat, b: &Pat) -> bool {
    match (a, b) {
        (Pat::Bool(x), Pat::Bool(y)) => x == y,
        (Pat::Int(x), Pat::Int(y)) => x == y,
        (
            Pat::Variant {
                def: d1, index: i1, ..
            },
            Pat::Variant {
                def: d2, index: i2, ..
            },
        ) => d1 == d2 && i1 == i2,
        (Pat::Tuple(x), Pat::Tuple(y)) => x.len() == y.len(),
        _ => false,
    }
}

fn specialize(matrix: &[Vec<Pat>], ctor: &Pat) -> Vec<Vec<Pat>> {
    let arity = ctor.arity();
    let mut result = Vec::new();
    for row in matrix {
        let Some((head, rest)) = row.split_first() else {
            continue;
        };
        match head {
            Pat::Wild => {
                let mut new_row = vec![Pat::Wild; arity];
                new_row.extend_from_slice(rest);
                result.push(new_row);
            }
            other if same_constructor(other, ctor) => {
                let mut new_row = other.args();
                new_row.extend_from_slice(rest);
                result.push(new_row);
            }
            _ => {}
        }
    }
    result
}

fn default(matrix: &[Vec<Pat>]) -> Vec<Vec<Pat>> {
    matrix
        .iter()
        .filter_map(|row| match row.split_first() {
            Some((Pat::Wild, rest)) => Some(rest.to_vec()),
            _ => None,
        })
        .collect()
}

fn wild_args(ctor: &Pat) -> Vec<Pat> {
    vec![Pat::Wild; ctor.arity()]
}

/// Rebuilds a full pattern from a constructor and the witness of its
/// specialized matrix (whose first `arity` entries are the constructor's
/// arguments).
fn reconstruct(ctor: &Pat, witness: &[Pat]) -> Vec<Pat> {
    let arity = ctor.arity();
    let args = witness[..arity].to_vec();
    let head = match ctor {
        Pat::Wild => Pat::Wild,
        Pat::Bool(value) => Pat::Bool(*value),
        Pat::Int(value) => Pat::Int(*value),
        Pat::Variant { def, index, .. } => Pat::Variant {
            def: *def,
            index: *index,
            args,
        },
        Pat::Tuple(_) => Pat::Tuple(args),
    };
    let mut result = vec![head];
    result.extend_from_slice(&witness[arity..]);
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    static EMPTY: std::sync::LazyLock<HashMap<DefId, Vec<usize>>> =
        std::sync::LazyLock::new(HashMap::new);

    fn info() -> CtorInfo<'static> {
        CtorInfo { enums: &EMPTY }
    }

    fn variant(def: u32, index: u32, args: Vec<Pat>) -> Pat {
        Pat::Variant {
            def: DefId(def),
            index,
            args,
        }
    }

    #[test]
    fn wildcard_only_is_not_exhaustive_against_int() {
        let matrix = vec![vec![Pat::Int(0)]];
        let witness = is_useful(&matrix, &[Pat::Wild], &info()).expect("witness");
        assert_eq!(witness, vec![Pat::Wild]);
    }

    #[test]
    fn wildcard_row_makes_int_match_exhaustive() {
        let matrix = vec![vec![Pat::Int(0)], vec![Pat::Wild]];
        assert_eq!(is_useful(&matrix, &[Pat::Wild], &info()), None);
    }

    #[test]
    fn bool_needs_both_cases() {
        let matrix = vec![vec![Pat::Bool(true)]];
        assert_eq!(
            is_useful(&matrix, &[Pat::Wild], &info()),
            Some(vec![Pat::Bool(false)])
        );
        let matrix = vec![vec![Pat::Bool(true)], vec![Pat::Bool(false)]];
        assert_eq!(is_useful(&matrix, &[Pat::Wild], &info()), None);
    }

    #[test]
    fn enum_completeness_uses_variant_table() {
        let mut enums = HashMap::new();
        enums.insert(DefId(0), vec![0usize, 2]);
        let info = CtorInfo { enums: &enums };

        let matrix = vec![vec![variant(0, 0, vec![])]];
        let witness = is_useful(&matrix, &[Pat::Wild], &info).expect("witness");
        assert_eq!(
            witness,
            vec![variant(0, 1, vec![Pat::Wild, Pat::Wild])],
            "missing variant with wildcard payload"
        );

        let matrix = vec![
            vec![variant(0, 0, vec![])],
            vec![variant(0, 1, vec![Pat::Wild, Pat::Wild])],
        ];
        assert_eq!(is_useful(&matrix, &[Pat::Wild], &info), None);
    }

    #[test]
    fn enum_payload_patterns_are_checked() {
        let mut enums = HashMap::new();
        enums.insert(DefId(0), vec![2usize]);
        let info = CtorInfo { enums: &enums };

        // Only `V0(true, _)` covered: `V0(false, _)` is missing.
        let matrix = vec![vec![variant(0, 0, vec![Pat::Bool(true), Pat::Wild])]];
        let witness = is_useful(&matrix, &[Pat::Wild], &info).expect("witness");
        assert_eq!(
            witness,
            vec![variant(0, 0, vec![Pat::Bool(false), Pat::Wild])]
        );
    }

    #[test]
    fn tuple_columns_are_products() {
        let matrix = vec![
            vec![Pat::Tuple(vec![Pat::Bool(true), Pat::Bool(true)])],
            vec![Pat::Tuple(vec![Pat::Bool(false), Pat::Bool(false)])],
        ];
        let witness = is_useful(&matrix, &[Pat::Wild], &info()).expect("witness");
        assert_eq!(
            witness,
            vec![Pat::Tuple(vec![Pat::Bool(true), Pat::Bool(false)])]
        );
    }

    #[test]
    fn arm_usefulness_detects_duplicates() {
        let matrix = vec![vec![Pat::Int(1)]];
        assert_eq!(is_useful(&matrix, &[Pat::Int(1)], &info()), None);
        assert!(is_useful(&matrix, &[Pat::Int(2)], &info()).is_some());
    }
}
