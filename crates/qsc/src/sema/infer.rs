//! Type inference primitives for generic call and construction checking.
//!
//! Scope is deliberately local: unification instantiates a callee's or
//! constructor's parameters from actual argument/field types. There is no
//! generalization and no inference outside those sites.

use std::collections::HashMap;

use crate::hir::{ParamId, Type};

/// Unifies `pattern` (which may contain parameters) with `actual`, filling
/// `subst`. On failure returns the mismatching `(pattern, actual)` pair.
pub fn unify(
    pattern: &Type,
    actual: &Type,
    subst: &mut HashMap<ParamId, Type>,
) -> Result<(), (Type, Type)> {
    if pattern == actual {
        return Ok(());
    }
    match (pattern, actual) {
        (Type::Error, _) | (_, Type::Error) => Ok(()),
        (Type::Param(param), other) => {
            if let Some(bound) = subst.get(&param.id).cloned() {
                return unify(&bound, other, subst);
            }
            if other.contains_param(param.id) {
                return Err((pattern.clone(), actual.clone()));
            }
            subst.insert(param.id, other.clone());
            Ok(())
        }
        // `Never` is the bottom type and coerces to anything.
        (Type::Never, _) | (_, Type::Never) => Ok(()),
        (Type::Tuple(left), Type::Tuple(right)) if left.len() == right.len() => {
            for (left, right) in left.iter().zip(right) {
                unify(left, right, subst)?;
            }
            Ok(())
        }
        (
            Type::Fn {
                params: left,
                ret: left_ret,
            },
            Type::Fn {
                params: right,
                ret: right_ret,
            },
        ) if left.len() == right.len() => {
            for (left, right) in left.iter().zip(right) {
                unify(left, right, subst)?;
            }
            unify(left_ret, right_ret, subst)
        }
        (
            Type::Ref {
                mutable: left_mutable,
                inner: left,
            },
            Type::Ref {
                mutable: right_mutable,
                inner: right,
            },
        ) if left_mutable == right_mutable => unify(left, right, subst),
        (
            Type::Adt {
                def: left_def,
                args: left,
            },
            Type::Adt {
                def: right_def,
                args: right,
            },
        ) if left_def == right_def && left.len() == right.len() => {
            for (left, right) in left.iter().zip(right) {
                unify(left, right, subst)?;
            }
            Ok(())
        }
        _ if pattern == actual => Ok(()),
        _ => Err((pattern.clone(), actual.clone())),
    }
}

/// Collects the type parameters appearing in `ty`, in first-occurrence order.
pub fn collect_params(ty: &Type, out: &mut Vec<ParamId>) {
    match ty {
        Type::Param(param) => {
            if !out.contains(&param.id) {
                out.push(param.id);
            }
        }
        Type::Tuple(elems) => {
            for elem in elems {
                collect_params(elem, out);
            }
        }
        Type::Fn { params, ret } => {
            for param in params {
                collect_params(param, out);
            }
            collect_params(ret, out);
        }
        Type::Ref { inner, .. } => collect_params(inner, out),
        Type::Adt { args, .. } => {
            for arg in args {
                collect_params(arg, out);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hir::{DefId, ParamRef};

    fn param(id: u32) -> Type {
        Type::Param(ParamRef {
            id: ParamId(id),
            name: format!("T{id}"),
        })
    }

    #[test]
    fn binds_a_parameter_to_a_concrete_type() {
        let mut subst = HashMap::new();
        assert!(unify(&param(0), &Type::Int, &mut subst).is_ok());
        assert_eq!(subst.get(&ParamId(0)), Some(&Type::Int));
    }

    #[test]
    fn reuses_existing_bindings() {
        let mut subst = HashMap::new();
        unify(&param(0), &Type::Int, &mut subst).unwrap();
        assert!(unify(&param(0), &Type::Int, &mut subst).is_ok());
        assert!(unify(&param(0), &Type::Bool, &mut subst).is_err());
    }

    #[test]
    fn unifies_nested_generic_applications() {
        let pattern = Type::Adt {
            def: DefId(1),
            args: vec![param(0), Type::Tuple(vec![param(1)])],
        };
        let actual = Type::Adt {
            def: DefId(1),
            args: vec![Type::Int, Type::Tuple(vec![Type::Bool])],
        };
        let mut subst = HashMap::new();
        assert!(unify(&pattern, &actual, &mut subst).is_ok());
        assert_eq!(subst.get(&ParamId(0)), Some(&Type::Int));
        assert_eq!(subst.get(&ParamId(1)), Some(&Type::Bool));
    }

    #[test]
    fn mismatched_constructors_fail() {
        let mut subst = HashMap::new();
        let error = unify(&Type::Int, &Type::Bool, &mut subst).unwrap_err();
        assert_eq!(error, (Type::Int, Type::Bool));
    }

    #[test]
    fn occurs_check_rejects_infinite_types() {
        let mut subst = HashMap::new();
        let recursive = Type::Tuple(vec![param(0)]);
        assert!(unify(&param(0), &recursive, &mut subst).is_err());
    }

    #[test]
    fn never_coerces() {
        let mut subst = HashMap::new();
        assert!(unify(&param(0), &Type::Never, &mut subst).is_ok());
        let mut subst = HashMap::new();
        assert!(unify(&Type::Never, &Type::Int, &mut subst).is_ok());
    }

    #[test]
    fn error_is_a_wildcard() {
        let mut subst = HashMap::new();
        assert!(unify(&Type::Error, &Type::Int, &mut subst).is_ok());
        assert!(subst.is_empty());
    }

    #[test]
    fn collect_params_is_structural() {
        let ty = Type::fn_type(
            vec![
                param(0),
                Type::Adt {
                    def: DefId(2),
                    args: vec![param(1), param(0)],
                },
            ],
            param(2),
        );
        let mut params = Vec::new();
        collect_params(&ty, &mut params);
        assert_eq!(params, vec![ParamId(0), ParamId(1), ParamId(2)]);
    }
}
