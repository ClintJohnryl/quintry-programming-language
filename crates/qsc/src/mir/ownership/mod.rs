//! Ownership analysis (M8.1).
//!
//! # Ownership semantics
//!
//! - Every value has exactly one owner.
//! - `Copy` values are duplicated on use; every other value is moved.
//! - Moving a place makes it (and its descendants) unavailable until it is
//!   reassigned.
//! - Fields are tracked independently: moving one field leaves the others
//!   usable, but using the aggregate as a whole is then an error.
//! - Parameters are owned by the callee and start available; other locals
//!   start uninitialized.
//!
//! # Copy classification (conservative and structural)
//!
//! `Int`, `Bool`, `Unit`, `Never`, function references and references are
//! `Copy`. Tuples and structs are `Copy` when every field is; enums when every
//! variant's payload is. `Text` is not `Copy`. Recursive types are
//! conservatively not `Copy`. There are no user-defined `Copy`/`Clone` traits.
//!
//! # Analysis
//!
//! [`dataflow`] performs a forward may-analysis over the MIR control-flow
//! graph (branch joins, loop backedges, fixed point) and reports:
//!
//! - `E0901` use of a (possibly) moved value
//! - `E0902` move from / assignment into a (possibly) moved value
//! - `E0903` use of a partially moved aggregate
//! - `E0904` use of an uninitialized value
//! - `E0905` analysis limit exceeded (internal safety valve)
//!
//! Borrowing (`&T`/`&mut T`) is not analyzed yet: references remain opaque
//! `Copy` values until M8.2.

pub mod borrows;
pub mod dataflow;
pub mod state;

use crate::diag::Span;
use crate::mir::{AdtInfo, AdtKind, MirType};

pub use borrows::check_borrows;
pub use dataflow::check_ownership;

/// A structured ownership diagnostic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnershipError {
    pub code: &'static str,
    pub message: String,
    /// Source file of the function the error belongs to.
    pub file: String,
    pub span: Span,
    /// Secondary spans with a label (for example the original move site).
    pub related: Vec<(Span, String)>,
}

/// Conservative structural `Copy` classification.
pub fn is_copy(adts: &[AdtInfo], ty: &MirType) -> bool {
    let mut visiting = Vec::new();
    is_copy_inner(adts, ty, &mut visiting)
}

fn is_copy_inner(adts: &[AdtInfo], ty: &MirType, visiting: &mut Vec<u32>) -> bool {
    match ty {
        MirType::Int
        | MirType::Bool
        | MirType::Unit
        | MirType::Never
        | MirType::Fn { .. }
        | MirType::Ref { .. }
        | MirType::Error => true,
        MirType::Text => false,
        MirType::Tuple(elems) => elems.iter().all(|elem| is_copy_inner(adts, elem, visiting)),
        MirType::Adt(adt) => {
            if visiting.contains(&adt.0) {
                return false;
            }
            visiting.push(adt.0);
            let info = &adts[adt.0 as usize];
            let result = match info.kind {
                AdtKind::Struct => info
                    .fields
                    .iter()
                    .all(|field| is_copy_inner(adts, field, visiting)),
                AdtKind::Enum => info.variants.iter().all(|variant| {
                    variant
                        .fields
                        .iter()
                        .all(|field| is_copy_inner(adts, field, visiting))
                }),
            };
            visiting.pop();
            result
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{AdtId, AdtInfo, VariantInfo};

    fn program(adts: Vec<AdtInfo>) -> Vec<AdtInfo> {
        adts
    }

    fn structure(name: &str, fields: Vec<MirType>) -> AdtInfo {
        AdtInfo {
            name: name.to_string(),
            kind: AdtKind::Struct,
            fields,
            variants: Vec::new(),
        }
    }

    #[test]
    fn scalars_are_copy() {
        let prog = program(Vec::new());
        for ty in [
            MirType::Int,
            MirType::Bool,
            MirType::Unit,
            MirType::Never,
            MirType::Fn {
                params: vec![],
                ret: Box::new(MirType::Int),
            },
            MirType::Ref {
                mutable: true,
                inner: Box::new(MirType::Int),
            },
        ] {
            assert!(is_copy(&prog, &ty), "{ty:?}");
        }
    }

    #[test]
    fn text_is_not_copy() {
        let prog = program(Vec::new());
        assert!(!is_copy(&prog, &MirType::Text));
    }

    #[test]
    fn text_moves_are_enforced() {
        let errors = crate::test_support::ownership_errors(
            "fn consume(t: Text) {} fn main() { let a = \"x\"; consume(a); consume(a); }",
        );
        assert!(
            errors.iter().any(|error| error.code == "E0901"),
            "{errors:?}"
        );
    }

    #[test]
    fn text_borrows_do_not_move() {
        let errors = crate::test_support::ownership_errors(
            "fn take(t: &Text) {} fn main() { let a = \"x\"; take(&a); take(&a); }",
        );
        assert!(errors.is_empty(), "{errors:?}");
    }

    #[test]
    fn structs_are_copy_when_all_fields_are() {
        let prog = program(vec![
            structure("Copyable", vec![MirType::Int, MirType::Bool]),
            structure("Owned", vec![MirType::Int, MirType::Text]),
        ]);
        assert!(is_copy(&prog, &MirType::Adt(AdtId(0))));
        assert!(!is_copy(&prog, &MirType::Adt(AdtId(1))));
    }

    #[test]
    fn enums_are_copy_when_all_payloads_are() {
        let prog = program(vec![
            AdtInfo {
                name: "Copyable".to_string(),
                kind: AdtKind::Enum,
                fields: Vec::new(),
                variants: vec![
                    VariantInfo {
                        name: "A".to_string(),
                        fields: vec![MirType::Int],
                    },
                    VariantInfo {
                        name: "B".to_string(),
                        fields: Vec::new(),
                    },
                ],
            },
            AdtInfo {
                name: "Owned".to_string(),
                kind: AdtKind::Enum,
                fields: Vec::new(),
                variants: vec![
                    VariantInfo {
                        name: "A".to_string(),
                        fields: vec![MirType::Text],
                    },
                    VariantInfo {
                        name: "B".to_string(),
                        fields: Vec::new(),
                    },
                ],
            },
        ]);
        assert!(is_copy(&prog, &MirType::Adt(AdtId(0))));
        assert!(!is_copy(&prog, &MirType::Adt(AdtId(1))));
    }

    #[test]
    fn recursive_types_are_not_copy() {
        let prog = program(vec![structure("S", vec![MirType::Adt(AdtId(0))])]);
        assert!(!is_copy(&prog, &MirType::Adt(AdtId(0))));
    }
}
