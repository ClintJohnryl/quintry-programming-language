//! Conservative repair suggestions for QRE.
//!
//! Suggestions are derived from structured errors only. They never invent
//! assumptions, rewrite proofs, produce proof terms, or claim that a repair is
//! valid: any suggested change still has to pass elaboration and the QPT
//! kernel.

use qpt::{ExpectedShape, KernelError, Prop};

/// A deterministic suggestion for a kernel rejection.
pub fn for_kernel_error(error: &KernelError) -> Option<String> {
    Some(match error {
        KernelError::DepthLimitExceeded { limit } => format!(
            "the proof exceeds the kernel recursion limit ({limit}): simplify it or split it into smaller theorems"
        ),
        KernelError::UnknownAssumption { .. } => {
            "the assumption index is out of scope: check the name and the enclosing proof block"
                .to_string()
        }
        KernelError::ConclusionMismatch { expected, actual } => match expected {
            Prop::And(..) => format!(
                "the proof establishes `{actual}`, but a conjunction is required: use `split` and prove both components"
            ),
            Prop::Or(..) => format!(
                "the proof establishes `{actual}`, but a disjunction is required: use `left`/`right`, or `cases` on an existing disjunction"
            ),
            Prop::Imp(..) => format!(
                "the proof establishes `{actual}`, but an implication is required: introduce the antecedent with `intro`"
            ),
            _ => format!(
                "the proof establishes `{actual}`, but `{expected}` is required: adjust the proof to the goal"
            ),
        },
        KernelError::ShapeMismatch { expected, .. } => match expected {
            ExpectedShape::Implication => {
                "the goal is an implication: introduce its antecedent with `intro name: A { ... }`"
                    .to_string()
            }
            ExpectedShape::Conjunction => {
                "the goal is a conjunction: use `split { ... } { ... }` and prove both components"
                    .to_string()
            }
            ExpectedShape::Disjunction => {
                "the goal is a disjunction: use `left { ... }` or `right { ... }` (or `cases` on an existing disjunction)"
                    .to_string()
            }
            ExpectedShape::Truth => "the goal is `true`: conclude with `trivial;`".to_string(),
        },
        KernelError::NotInferable { .. } => {
            "this position needs an assumption or an elimination form; bind the intermediate result to an assumption first"
                .to_string()
        }
    })
}

/// A deterministic suggestion for an elaboration diagnostic code.
pub fn for_diagnostic(code: &str) -> Option<String> {
    Some(match code {
        "E1001" => {
            "declare the atom as a theorem parameter of type `prop`, e.g. `theorem t(P: prop): ...`"
                .to_string()
        }
        "E1002" => "theorem parameters must be `NAME: prop` and unique".to_string(),
        "E1003" => {
            "check for a misspelled name, or an assumption introduced in a different branch or block"
                .to_string()
        }
        "E1004" => {
            "the proof step does not match the current goal: inspect the expected proposition"
                .to_string()
        }
        "E1005" => {
            "every proof block needs exactly one concluding statement after its assumptions"
                .to_string()
        }
        "E1006" => {
            "the kernel rejected the proof: see the kernel error for the violated rule".to_string()
        }
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn suggestions_are_deterministic_and_relevant() {
        let error = KernelError::ConclusionMismatch {
            expected: Prop::and(Prop::True, Prop::False),
            actual: Prop::True,
        };
        let first = for_kernel_error(&error);
        assert_eq!(first, for_kernel_error(&error));
        assert!(first.as_deref().unwrap().contains("split"));
    }

    #[test]
    fn shape_suggestions_match_the_required_shape() {
        let error = KernelError::ShapeMismatch {
            expected: ExpectedShape::Implication,
            actual: Prop::True,
        };
        assert!(
            for_kernel_error(&error)
                .as_deref()
                .unwrap()
                .contains("intro")
        );
    }

    #[test]
    fn unknown_diagnostic_codes_have_no_suggestion() {
        assert_eq!(for_diagnostic("E9999"), None);
    }
}
