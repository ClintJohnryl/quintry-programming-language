//! The trusted proof checker.
//!
//! # Judgment
//!
//! `Γ ⊢ p`: under the assumptions in `Γ`, proposition `p` has a proof.
//!
//! The checker implements the judgment for explicit proof terms in
//! bidirectional form:
//!
//! - [`check`] / `check_term`: `Γ ⊢ term : p` - `term` proves `p`.
//! - `infer_term`: `Γ ⊢ term ⇒ q` - computes the proposition `term` proves.
//!
//! Introduction forms are checked against an expected proposition;
//! elimination forms are inferred and then compared. Every rule is explicit:
//!
//! ```text
//! Γ ⊢ p            (p at de Bruijn index n)          Γ, A ⊢ body : B
//! ──────────────── var                        ─────────────────────── →I
//! Γ ⊢ #n : p                                     Γ ⊢ (→I body) : A → B
//!
//! Γ ⊢ f : A → B    Γ ⊢ a : A        Γ ⊢ pair : A ∧ B     Γ ⊢ pair : A ∧ B
//! ───────────────────────── →E     ──────────────── ∧E₁   ──────────────── ∧E₂
//!        Γ ⊢ f a : B                  Γ ⊢ ∧E₁(pair) : A      Γ ⊢ ∧E₂(pair) : B
//!
//! Γ ⊢ l : A    Γ ⊢ r : B            Γ ⊢ p : A            Γ ⊢ p : B
//! ───────────────────── ∧I          ─────────── ∨I₁      ─────────── ∨I₂
//!  Γ ⊢ ∧I(l, r) : A ∧ B              Γ ⊢ p : A ∨ B        Γ ⊢ p : A ∨ B
//!
//! Γ ⊢ d : A ∨ B    Γ, A ⊢ l : C    Γ, B ⊢ r : C
//! ───────────────────────────────────────────── ∨E
//!              Γ ⊢ ∨E(d, l, r) : C
//!
//! ─────────────── ⊤I          Γ ⊢ p : ⊥
//! Γ ⊢ ⊤I : ⊤                 ────────── ⊥E
//!                            Γ ⊢ ⊥E(p) : C
//! ```
//!
//! Context extension is scoped: `→I` and `∨E` push an assumption, check, and
//! always restore the context, including on errors. Assumptions are addressed
//! by de Bruijn index (stable structural identity, no name ambiguity).

use std::fmt;

use crate::prop::Prop;
use crate::term::Term;
use crate::{VerificationResult, VerificationStatus};

/// Resource limits of the checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Maximum recursion depth while checking a proof term.
    pub max_depth: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { max_depth: 1024 }
    }
}

/// A stack of assumptions. Index 0 is the outermost assumption; de Bruijn
/// indices count from the innermost.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub struct Context {
    assumptions: Vec<Prop>,
}

impl Context {
    pub fn new() -> Self {
        Context::default()
    }

    pub fn from_assumptions(assumptions: Vec<Prop>) -> Self {
        Context { assumptions }
    }

    pub fn push(&mut self, assumption: Prop) {
        self.assumptions.push(assumption);
    }

    pub fn pop(&mut self) -> Option<Prop> {
        self.assumptions.pop()
    }

    pub fn len(&self) -> usize {
        self.assumptions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.assumptions.is_empty()
    }

    /// Assumption at a de Bruijn index (0 = innermost).
    ///
    /// Duplicate propositions are distinct assumptions at distinct indices;
    /// there is no name lookup to become ambiguous.
    pub fn get(&self, index: u32) -> Option<&Prop> {
        self.assumptions.iter().rev().nth(index as usize)
    }
}

/// The kind of proposition a rule requires. Part of the structured kernel
/// error, so consumers never parse display strings.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExpectedShape {
    Truth,
    Implication,
    Conjunction,
    Disjunction,
}

impl ExpectedShape {
    pub fn describe(self) -> &'static str {
        match self {
            ExpectedShape::Truth => "the proposition `⊤`",
            ExpectedShape::Implication => "an implication",
            ExpectedShape::Conjunction => "a conjunction",
            ExpectedShape::Disjunction => "a disjunction",
        }
    }
}

/// Why a proof term was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KernelError {
    /// The checker exceeded [`Limits::max_depth`].
    DepthLimitExceeded { limit: usize },
    /// A de Bruijn index has no corresponding assumption.
    UnknownAssumption { index: u32, context_len: usize },
    /// The proof establishes a different proposition than the expected one.
    ConclusionMismatch { expected: Prop, actual: Prop },
    /// The proof form requires a proposition of a different shape.
    ShapeMismatch {
        expected: ExpectedShape,
        actual: Prop,
    },
    /// An introduction form appeared where only an inferable form is allowed.
    NotInferable { term: &'static str },
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            KernelError::DepthLimitExceeded { limit } => {
                write!(f, "proof checking exceeded the recursion limit ({limit})")
            }
            KernelError::UnknownAssumption { index, context_len } => write!(
                f,
                "assumption #{index} does not exist in a context of {context_len} assumption(s)"
            ),
            KernelError::ConclusionMismatch { expected, actual } => write!(
                f,
                "the proof establishes `{actual}`, but `{expected}` was expected"
            ),
            KernelError::ShapeMismatch { expected, actual } => {
                write!(f, "expected {}, found `{actual}`", expected.describe())
            }
            KernelError::NotInferable { term } => {
                write!(f, "the {term} has no inferable conclusion in this position")
            }
        }
    }
}

/// Checks that `proof` proves `proposition` under `context`.
///
/// This is the only acceptance path. It cannot be influenced by anything
/// except the context, the proposition and the proof term.
pub fn check(
    context: &Context,
    proposition: &Prop,
    proof: &Term,
    limits: Limits,
) -> Result<(), KernelError> {
    let mut context = context.clone();
    check_term(&mut context, proof, proposition, 0, &limits)
}

fn enter(depth: usize, limits: &Limits) -> Result<usize, KernelError> {
    if depth >= limits.max_depth {
        return Err(KernelError::DepthLimitExceeded {
            limit: limits.max_depth,
        });
    }
    Ok(depth + 1)
}

fn check_term(
    context: &mut Context,
    term: &Term,
    expected: &Prop,
    depth: usize,
    limits: &Limits,
) -> Result<(), KernelError> {
    let depth = enter(depth, limits)?;
    match term {
        Term::TrueIntro => match expected {
            Prop::True => Ok(()),
            other => Err(KernelError::ShapeMismatch {
                expected: ExpectedShape::Truth,
                actual: other.clone(),
            }),
        },
        Term::ImpIntro(body) => match expected {
            Prop::Imp(antecedent, consequent) => {
                context.push((**antecedent).clone());
                let result = check_term(context, body, consequent, depth, limits);
                context.pop();
                result
            }
            other => Err(KernelError::ShapeMismatch {
                expected: ExpectedShape::Implication,
                actual: other.clone(),
            }),
        },
        Term::AndIntro(left, right) => match expected {
            Prop::And(left_prop, right_prop) => {
                check_term(context, left, left_prop, depth, limits)?;
                check_term(context, right, right_prop, depth, limits)
            }
            other => Err(KernelError::ShapeMismatch {
                expected: ExpectedShape::Conjunction,
                actual: other.clone(),
            }),
        },
        Term::OrIntroLeft(proof) => match expected {
            Prop::Or(left, _) => check_term(context, proof, left, depth, limits),
            other => Err(KernelError::ShapeMismatch {
                expected: ExpectedShape::Disjunction,
                actual: other.clone(),
            }),
        },
        Term::OrIntroRight(proof) => match expected {
            Prop::Or(_, right) => check_term(context, proof, right, depth, limits),
            other => Err(KernelError::ShapeMismatch {
                expected: ExpectedShape::Disjunction,
                actual: other.clone(),
            }),
        },
        Term::FalseElim(proof) => check_term(context, proof, &Prop::False, depth, limits),
        Term::OrElim(disjunction, left_branch, right_branch) => {
            let disjunction_prop = infer_term(context, disjunction, depth, limits)?;
            let Prop::Or(left, right) = disjunction_prop else {
                return Err(KernelError::ShapeMismatch {
                    expected: ExpectedShape::Disjunction,
                    actual: disjunction_prop,
                });
            };
            context.push((*left).clone());
            let left_result = check_term(context, left_branch, expected, depth, limits);
            context.pop();
            left_result?;
            context.push((*right).clone());
            let right_result = check_term(context, right_branch, expected, depth, limits);
            context.pop();
            right_result
        }
        Term::Var(_) | Term::ImpElim(..) | Term::AndElimLeft(_) | Term::AndElimRight(_) => {
            let actual = infer_term(context, term, depth, limits)?;
            if &actual == expected {
                Ok(())
            } else {
                Err(KernelError::ConclusionMismatch {
                    expected: expected.clone(),
                    actual,
                })
            }
        }
    }
}

fn infer_term(
    context: &mut Context,
    term: &Term,
    depth: usize,
    limits: &Limits,
) -> Result<Prop, KernelError> {
    let depth = enter(depth, limits)?;
    match term {
        Term::Var(index) => context
            .get(*index)
            .cloned()
            .ok_or(KernelError::UnknownAssumption {
                index: *index,
                context_len: context.len(),
            }),
        Term::ImpElim(function, argument) => {
            let function_prop = infer_term(context, function, depth, limits)?;
            let Prop::Imp(antecedent, consequent) = function_prop else {
                return Err(KernelError::ShapeMismatch {
                    expected: ExpectedShape::Implication,
                    actual: function_prop,
                });
            };
            check_term(context, argument, &antecedent, depth, limits)?;
            Ok(*consequent)
        }
        Term::AndElimLeft(pair) => {
            let pair_prop = infer_term(context, pair, depth, limits)?;
            match pair_prop {
                Prop::And(left, _) => Ok(*left),
                other => Err(KernelError::ShapeMismatch {
                    expected: ExpectedShape::Conjunction,
                    actual: other,
                }),
            }
        }
        Term::AndElimRight(pair) => {
            let pair_prop = infer_term(context, pair, depth, limits)?;
            match pair_prop {
                Prop::And(_, right) => Ok(*right),
                other => Err(KernelError::ShapeMismatch {
                    expected: ExpectedShape::Conjunction,
                    actual: other,
                }),
            }
        }
        other => Err(KernelError::NotInferable {
            term: other.kind_name(),
        }),
    }
}

/// Classifies an optional proof object:
///
/// - no proof: [`VerificationStatus::Unproven`] (never "invalid"),
/// - rejected proof: [`VerificationStatus::Invalid`] with the kernel error,
/// - accepted proof: [`VerificationStatus::Verified`].
pub fn verify(
    context: &Context,
    proposition: &Prop,
    proof: Option<&Term>,
    limits: Limits,
) -> VerificationResult {
    match proof {
        None => VerificationResult {
            status: VerificationStatus::Unproven,
            error: None,
        },
        Some(proof) => match check(context, proposition, proof, limits) {
            Ok(()) => VerificationResult {
                status: VerificationStatus::Verified,
                error: None,
            },
            Err(error) => VerificationResult {
                status: VerificationStatus::Invalid,
                error: Some(error),
            },
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn limits() -> Limits {
        Limits::default()
    }

    /// Distinct compound propositions used as opaque test values.
    fn a() -> Prop {
        Prop::and(Prop::True, Prop::False)
    }

    fn b() -> Prop {
        Prop::or(Prop::True, Prop::True)
    }

    fn c() -> Prop {
        Prop::imp(Prop::True, Prop::False)
    }

    // -- logical propositions ---------------------------------------------------

    #[test]
    fn truth_introduction() {
        assert!(check(&Context::new(), &Prop::True, &Term::TrueIntro, limits()).is_ok());
    }

    #[test]
    fn assumption_lookup() {
        let context = Context::from_assumptions(vec![a()]);
        assert!(check(&context, &a(), &Term::Var(0), limits()).is_ok());
    }

    #[test]
    fn assumption_indices_are_ordered() {
        let context = Context::from_assumptions(vec![a(), b()]);
        assert!(check(&context, &b(), &Term::Var(0), limits()).is_ok());
        assert!(check(&context, &a(), &Term::Var(1), limits()).is_ok());
        let error = check(&context, &a(), &Term::Var(2), limits()).unwrap_err();
        assert_eq!(
            error,
            KernelError::UnknownAssumption {
                index: 2,
                context_len: 2
            }
        );
    }

    #[test]
    fn implication_introduction() {
        // A → A
        let proposition = Prop::imp(a(), a());
        let proof = Term::ImpIntro(Box::new(Term::Var(0)));
        assert!(check(&Context::new(), &proposition, &proof, limits()).is_ok());
    }

    #[test]
    fn implication_elimination() {
        // Γ = [A, A → B] ⊢ B
        let context = Context::from_assumptions(vec![a(), Prop::imp(a(), b())]);
        let proof = Term::ImpElim(Box::new(Term::Var(0)), Box::new(Term::Var(1)));
        assert!(check(&context, &b(), &proof, limits()).is_ok());
    }

    #[test]
    fn nested_implications() {
        // A → (B → A)
        let proposition = Prop::imp(a(), Prop::imp(b(), a()));
        let proof = Term::ImpIntro(Box::new(Term::ImpIntro(Box::new(Term::Var(1)))));
        assert!(check(&Context::new(), &proposition, &proof, limits()).is_ok());
    }

    #[test]
    fn conjunction_introduction_and_elimination() {
        let context = Context::from_assumptions(vec![a(), b()]);
        let pair = Term::AndIntro(Box::new(Term::Var(1)), Box::new(Term::Var(0)));
        assert!(check(&context, &Prop::and(a(), b()), &pair, limits()).is_ok());

        // Elimination forms require an inferable premise (an assumption), not
        // an introduction form.
        let context = Context::from_assumptions(vec![Prop::and(a(), b())]);
        let left = Term::AndElimLeft(Box::new(Term::Var(0)));
        assert!(check(&context, &a(), &left, limits()).is_ok());
        let right = Term::AndElimRight(Box::new(Term::Var(0)));
        assert!(check(&context, &b(), &right, limits()).is_ok());
    }

    #[test]
    fn disjunction_introduction() {
        let context = Context::from_assumptions(vec![a()]);
        let proposition = Prop::or(a(), b());
        assert!(
            check(
                &context,
                &proposition,
                &Term::OrIntroLeft(Box::new(Term::Var(0))),
                limits()
            )
            .is_ok()
        );
        let context = Context::from_assumptions(vec![b()]);
        assert!(
            check(
                &context,
                &proposition,
                &Term::OrIntroRight(Box::new(Term::Var(0))),
                limits()
            )
            .is_ok()
        );
    }

    #[test]
    fn disjunction_elimination() {
        // Γ = [A ∨ B] ⊢ A ∨ B, by case analysis rebuilding the disjunction.
        let context = Context::from_assumptions(vec![Prop::or(a(), b())]);
        let proof = Term::OrElim(
            Box::new(Term::Var(0)),
            Box::new(Term::OrIntroLeft(Box::new(Term::Var(0)))),
            Box::new(Term::OrIntroRight(Box::new(Term::Var(0)))),
        );
        assert!(check(&context, &Prop::or(a(), b()), &proof, limits()).is_ok());
    }

    #[test]
    fn falsehood_elimination() {
        let context = Context::from_assumptions(vec![Prop::False]);
        let proof = Term::FalseElim(Box::new(Term::Var(0)));
        assert!(check(&context, &c(), &proof, limits()).is_ok());
    }

    #[test]
    fn nested_propositions() {
        // (A ∧ B) → B
        let proposition = Prop::imp(Prop::and(a(), b()), b());
        let proof = Term::ImpIntro(Box::new(Term::AndElimRight(Box::new(Term::Var(0)))));
        assert!(check(&Context::new(), &proposition, &proof, limits()).is_ok());
    }

    // -- context management ---------------------------------------------------------

    #[test]
    fn context_is_restored_after_nested_scopes() {
        let mut context = Context::from_assumptions(vec![a()]);
        let before = context.clone();
        // A failed implication introduction must still restore the context.
        let result = check_term(
            &mut context,
            &Term::ImpIntro(Box::new(Term::Var(5))),
            &Prop::imp(b(), b()),
            0,
            &limits(),
        );
        assert!(result.is_err());
        assert_eq!(context, before);
    }

    #[test]
    fn duplicate_assumptions_are_distinct() {
        let context = Context::from_assumptions(vec![a(), a()]);
        assert_eq!(context.get(0), Some(&a()));
        assert_eq!(context.get(1), Some(&a()));
        assert!(check(&context, &a(), &Term::Var(1), limits()).is_ok());
        assert_eq!(context.get(2), None);
    }

    // -- invalid proofs ----------------------------------------------------------------

    #[test]
    fn wrong_proposition_is_rejected() {
        let context = Context::from_assumptions(vec![a()]);
        let error = check(&context, &b(), &Term::Var(0), limits()).unwrap_err();
        assert!(matches!(error, KernelError::ConclusionMismatch { .. }));
    }

    #[test]
    fn missing_premise_is_rejected() {
        // A → B applied to B instead of A.
        let context = Context::from_assumptions(vec![Prop::imp(a(), b()), b()]);
        let proof = Term::ImpElim(Box::new(Term::Var(0)), Box::new(Term::Var(1)));
        assert!(check(&context, &b(), &proof, limits()).is_err());
    }

    #[test]
    fn invalid_elimination_is_rejected() {
        // ∧-elimination applied to an implication.
        let context = Context::from_assumptions(vec![Prop::imp(a(), b())]);
        let proof = Term::AndElimLeft(Box::new(Term::Var(0)));
        let error = check(&context, &a(), &proof, limits()).unwrap_err();
        assert!(matches!(error, KernelError::ShapeMismatch { .. }));
    }

    #[test]
    fn invalid_branch_proof_is_rejected() {
        let context = Context::from_assumptions(vec![Prop::or(a(), b())]);
        // Right branch proves B, not the expected A.
        let proof = Term::OrElim(
            Box::new(Term::Var(0)),
            Box::new(Term::Var(0)),
            Box::new(Term::Var(0)),
        );
        assert!(check(&context, &a(), &proof, limits()).is_err());
    }

    #[test]
    fn invalid_context_reference_is_rejected() {
        let error = check(&Context::new(), &a(), &Term::Var(0), limits()).unwrap_err();
        assert_eq!(
            error,
            KernelError::UnknownAssumption {
                index: 0,
                context_len: 0
            }
        );
    }

    #[test]
    fn non_inferable_term_is_rejected() {
        // Using an introduction form as a function.
        let proof = Term::ImpElim(Box::new(Term::TrueIntro), Box::new(Term::TrueIntro));
        let error = check(&Context::new(), &Prop::True, &proof, limits()).unwrap_err();
        assert!(matches!(error, KernelError::NotInferable { .. }));
    }

    #[test]
    fn depth_limit_is_enforced() {
        let proposition = Prop::True;
        let proof = Term::TrueIntro;
        let tight = Limits { max_depth: 1 };
        assert!(check(&Context::new(), &proposition, &proof, tight).is_ok());
        let too_tight = Limits { max_depth: 0 };
        assert_eq!(
            check(&Context::new(), &proposition, &proof, too_tight).unwrap_err(),
            KernelError::DepthLimitExceeded { limit: 0 }
        );
    }

    // -- status model ---------------------------------------------------------------------

    #[test]
    fn missing_proof_is_unproven() {
        let result = verify(&Context::new(), &a(), None, limits());
        assert_eq!(result.status, VerificationStatus::Unproven);
        assert_eq!(result.error, None);
    }

    #[test]
    fn rejected_proof_is_invalid() {
        let result = verify(&Context::new(), &a(), Some(&Term::TrueIntro), limits());
        assert_eq!(result.status, VerificationStatus::Invalid);
        assert!(result.error.is_some());
    }

    #[test]
    fn accepted_proof_is_verified() {
        let result = verify(
            &Context::new(),
            &Prop::True,
            Some(&Term::TrueIntro),
            limits(),
        );
        assert_eq!(result.status, VerificationStatus::Verified);
        assert_eq!(result.error, None);
    }

    #[test]
    fn shape_errors_are_structured() {
        // `→I` against a non-implication.
        let proof = Term::ImpIntro(Box::new(Term::TrueIntro));
        let error = check(&Context::new(), &a(), &proof, limits()).unwrap_err();
        assert!(matches!(
            error,
            KernelError::ShapeMismatch {
                expected: ExpectedShape::Implication,
                ..
            }
        ));

        // `∧I` against a non-conjunction.
        let proof = Term::AndIntro(Box::new(Term::TrueIntro), Box::new(Term::TrueIntro));
        let error = check(&Context::new(), &b(), &proof, limits()).unwrap_err();
        assert!(matches!(
            error,
            KernelError::ShapeMismatch {
                expected: ExpectedShape::Conjunction,
                ..
            }
        ));

        // `∨I₁` against a non-disjunction.
        let proof = Term::OrIntroLeft(Box::new(Term::TrueIntro));
        let error = check(&Context::new(), &a(), &proof, limits()).unwrap_err();
        assert!(matches!(
            error,
            KernelError::ShapeMismatch {
                expected: ExpectedShape::Disjunction,
                ..
            }
        ));

        // `⊤I` against a non-truth.
        let error = check(&Context::new(), &a(), &Term::TrueIntro, limits()).unwrap_err();
        assert!(matches!(
            error,
            KernelError::ShapeMismatch {
                expected: ExpectedShape::Truth,
                ..
            }
        ));
    }

    #[test]
    fn claimed_validity_cannot_authorize_a_proof() {
        // A perfectly valid proof of `⊤` is still rejected for another
        // proposition: only the kernel's rules decide, and there is no
        // metadata channel through which a claim could be smuggled in.
        let result = verify(&Context::new(), &a(), Some(&Term::TrueIntro), limits());
        assert_eq!(result.status, VerificationStatus::Invalid);
    }
}
