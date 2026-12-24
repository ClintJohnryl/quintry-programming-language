//! Explanation generation for QRE.
//!
//! Explanations are derived from structured theorem reports: recorded proof
//! events, the kernel error and elaboration diagnostics. When a kernel
//! rejection must be pinned to a statement, events are re-checked with the
//! **public QPT API** using their exact recorded context, goal and term - never
//! a reconstructed context, and never re-implemented kernel rules.

use qpt::{ExpectedShape, KernelError, Prop, VerificationStatus};

use super::suggest;
use super::{Explanation, ExplanationCategory};
use crate::diag::{LineIndex, Severity, Span};
use crate::sema::contracts::ContractObligation;
use crate::sema::elaborate::{ProofEvent, TheoremCheck};

pub fn explain(theorem: &TheoremCheck, source: &str, file: &str) -> Explanation {
    match theorem.status {
        VerificationStatus::Verified => verified(theorem, source, file),
        VerificationStatus::Invalid => invalid(theorem, source, file),
        VerificationStatus::Unproven => unproven(theorem, source, file),
    }
}

fn location(source: &str, file: &str, span: Span) -> String {
    let index = LineIndex::new(source);
    format!("{file}:{}", index.render_span(source, span))
}

fn verified(theorem: &TheoremCheck, source: &str, file: &str) -> Explanation {
    Explanation {
        status: theorem.status,
        subject: format!("theorem `{}`", theorem.name),
        category: ExplanationCategory::Verified,
        summary: format!(
            "the QPT kernel accepted the proof of `{}`.",
            theorem.proposition
        ),
        details: vec![
            "the proposition follows from the stated assumptions under the QPT proof rules"
                .to_string(),
            "atomic propositions are formal: nothing is claimed about their real-world truth"
                .to_string(),
        ],
        location: Some(location(source, file, theorem.span)),
        suggestion: None,
    }
}

fn invalid(theorem: &TheoremCheck, source: &str, file: &str) -> Explanation {
    // Prefer the original structured kernel error; only narrow to a statement
    // when the report has provenance and the event fails under its exact
    // recorded context.
    let failing = failing_event(theorem);
    let error = failing
        .as_ref()
        .map(|(_, error)| error.clone())
        .or_else(|| theorem.kernel_error.clone());

    let mut details = Vec::new();
    let mut relevant_span = theorem.span;
    if let Some((event, _)) = &failing {
        relevant_span = event.span;
        details.push(format!(
            "proof statement at {} has goal `{}`",
            location(source, file, event.span),
            event.goal
        ));
        if event.assumptions.is_empty() {
            details.push("active assumptions: none".to_string());
        } else {
            let assumptions = event
                .assumption_names
                .iter()
                .zip(&event.assumptions)
                .map(|(name, prop)| format!("{name}: {prop}"))
                .collect::<Vec<_>>()
                .join(", ");
            details.push(format!("active assumptions: {assumptions}"));
        }
    } else {
        details.push("no proof statement could be identified as the failure".to_string());
    }

    let category = match &error {
        Some(error) => categorize(error),
        None => ExplanationCategory::PropositionMismatch,
    };
    if let Some(error) = &error {
        match error {
            KernelError::ConclusionMismatch { expected, actual } => {
                details.push(format!("expected: `{expected}`"));
                details.push(format!("actual: `{actual}`"));
            }
            KernelError::ShapeMismatch { expected, actual } => {
                details.push(format!("required shape: {}", expected.describe()));
                details.push(format!("actual: `{actual}`"));
            }
            KernelError::UnknownAssumption { index, context_len } => {
                details.push(format!(
                    "assumption #{index} is out of scope ({context_len} assumption(s) active)"
                ));
            }
            KernelError::DepthLimitExceeded { limit } => {
                details.push(format!("the kernel recursion limit ({limit}) was reached"));
            }
            KernelError::NotInferable { term } => {
                details.push(format!("the {term} has no inferable conclusion here"));
            }
        }
    }

    Explanation {
        status: theorem.status,
        subject: format!("theorem `{}`", theorem.name),
        category,
        summary: match &error {
            Some(error) => format!("the QPT kernel rejected the proof: {error}"),
            None => "the QPT kernel rejected the proof".to_string(),
        },
        details,
        location: Some(location(source, file, relevant_span)),
        suggestion: error.as_ref().and_then(suggest::for_kernel_error),
    }
}

fn unproven(theorem: &TheoremCheck, source: &str, file: &str) -> Explanation {
    // Elaboration failures are not kernel rejections and are explained as such.
    if let Some(diagnostic) = theorem
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.severity == Severity::Error)
    {
        let category = match diagnostic.code {
            "E1003" => ExplanationCategory::AssumptionFailure,
            "E1001" => ExplanationCategory::PropositionMismatch,
            _ => ExplanationCategory::ElaborationFailure,
        };
        return Explanation {
            status: theorem.status,
            subject: format!("theorem `{}`", theorem.name),
            category,
            summary: format!("the proof could not be elaborated: {}", diagnostic.message),
            details: vec![format!(
                "elaboration error {} at {}",
                diagnostic.code,
                location(source, file, diagnostic.span)
            )],
            location: Some(location(source, file, diagnostic.span)),
            suggestion: suggest::for_diagnostic(diagnostic.code),
        };
    }

    Explanation {
        status: theorem.status,
        subject: format!("theorem `{}`", theorem.name),
        category: ExplanationCategory::Unproven,
        summary: "no proof was supplied, so the theorem is UNPROVEN.".to_string(),
        details: vec!["the kernel has not seen a proof for this theorem".to_string()],
        location: Some(location(source, file, theorem.span)),
        suggestion: Some("supply a proof block for this theorem".to_string()),
    }
}

/// Explains a contract obligation.
///
/// The status is copied from the obligation; QRE never assigns or changes it,
/// and the suggestion is never presented as a verified fix.
pub fn explain_contract(obligation: &ContractObligation, source: &str, file: &str) -> Explanation {
    let call = obligation.call_site.as_ref();
    let mut details = Vec::new();
    if let Some(call) = call {
        details.push(format!("call to `{}`", call.callee));
        details.push(format!(
            "precondition declared at {}",
            call.contract_location
        ));
    }
    if obligation.assumptions.is_empty() {
        details.push(if call.is_some() {
            "no caller assumptions are available".to_string()
        } else {
            "no preconditions are assumed".to_string()
        });
    } else {
        for assumption in &obligation.assumptions {
            details.push(format!("assumes: `{assumption}`"));
        }
    }
    details.push(format!("goal: `{}`", obligation.goal));
    if let Some(countermodel) = &obligation.countermodel {
        details.push(format!(
            "countermodel (explanatory only, not a status): {countermodel}"
        ));
    }
    if obligation.vacuous {
        details.push(
            "the preconditions are inconsistent: QPT proved ⊥ from them, so this outcome is vacuous"
                .to_string(),
        );
    }
    if let Some(error) = &obligation.kernel_error {
        if obligation.status == VerificationStatus::Unproven {
            details.push(format!(
                "the last candidate proof was rejected by QPT (not evidence of invalidity): {error}"
            ));
        } else {
            details.push(format!("QPT kernel: {error}"));
        }
    }

    let (category, summary, suggestion) = match obligation.status {
        VerificationStatus::Verified => (
            ExplanationCategory::Verified,
            if call.is_some() {
                format!(
                    "QPT accepted a proof of the precondition `{}` at this call.",
                    obligation.goal
                )
            } else {
                format!(
                    "QPT accepted a proof of the postcondition `{}`.",
                    obligation.goal
                )
            },
            None,
        ),
        VerificationStatus::Invalid if obligation.refuted => (
            ExplanationCategory::ContractRefuted,
            if call.is_some() {
                format!(
                    "QPT accepted a refutation: the precondition `{}` cannot hold at this call.",
                    obligation.goal
                )
            } else {
                format!(
                    "QPT accepted a refutation: `{}` cannot hold under the preconditions.",
                    obligation.goal
                )
            },
            Some(if call.is_some() {
                "this call cannot satisfy the precondition: change the arguments or strengthen the caller's assumptions".to_string()
            } else {
                "strengthen the `requires` clauses or weaken the `ensures` clause".to_string()
            }),
        ),
        // Defensive: INVALID is only assigned from an accepted refutation, so
        // this branch means the record itself is inconsistent.
        VerificationStatus::Invalid => (
            ExplanationCategory::PropositionMismatch,
            "the obligation is INVALID but no refutation evidence was recorded.".to_string(),
            Some("this is inconsistent with the verification record: report it as a compiler bug".to_string()),
        ),
        VerificationStatus::Unproven => (
            ExplanationCategory::Unproven,
            format!(
                "no QPT proof or refutation was found for `{}`.",
                obligation.goal
            ),
            Some(
                "this is UNPROVEN, not verified: add `requires` clauses that entail it, or simplify the expression"
                    .to_string(),
            ),
        ),
    };

    Explanation {
        status: obligation.status,
        subject: match call {
            Some(call) => format!("call to `{}` (requires[{}])", call.callee, obligation.index),
            None => format!(
                "contract `{}::{}[{}]`",
                obligation.function,
                obligation.kind.as_str(),
                obligation.index
            ),
        },
        category,
        summary,
        details,
        location: Some(location(source, file, obligation.span)),
        suggestion,
    }
}

/// Finds the first recorded proof event that the kernel rejects, re-checking
/// it with its **exact** recorded context, goal and term through the public
/// QPT API. Events are recorded in elaboration order, so the first failure is
/// the innermost relevant one.
fn failing_event(theorem: &TheoremCheck) -> Option<(ProofEvent, KernelError)> {
    for event in &theorem.events {
        let context = qpt::Context::from_assumptions(event.assumptions.clone());
        match qpt::check(&context, &event.goal, &event.term, qpt::Limits::default()) {
            Ok(()) => {}
            Err(error) => return Some((event.clone(), error)),
        }
    }
    None
}

fn categorize(error: &KernelError) -> ExplanationCategory {
    match error {
        KernelError::DepthLimitExceeded { .. } => ExplanationCategory::ResourceLimit,
        KernelError::UnknownAssumption { .. } => ExplanationCategory::AssumptionFailure,
        KernelError::ConclusionMismatch { expected, .. } => match expected {
            Prop::Imp(..) => ExplanationCategory::ImplicationFailure,
            Prop::And(..) => ExplanationCategory::ConjunctionFailure,
            Prop::Or(..) => ExplanationCategory::DisjunctionFailure,
            Prop::False => ExplanationCategory::FalsehoodElimination,
            _ => ExplanationCategory::PropositionMismatch,
        },
        KernelError::ShapeMismatch { expected, .. } => match expected {
            ExpectedShape::Implication => ExplanationCategory::ImplicationFailure,
            ExpectedShape::Conjunction => ExplanationCategory::ConjunctionFailure,
            ExpectedShape::Disjunction => ExplanationCategory::DisjunctionFailure,
            ExpectedShape::Truth => ExplanationCategory::PropositionMismatch,
        },
        KernelError::NotInferable { .. } => ExplanationCategory::PropositionMismatch,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sema::elaborate::TheoremCheck;

    fn explain_source(source: &str) -> Explanation {
        let out = crate::test_support::analyze_one(source);
        assert_eq!(out.theorems.len(), 1, "expected exactly one theorem");
        explain(&out.theorems[0], &out.sources[0], "main.q")
    }

    fn fabricated(error: KernelError) -> TheoremCheck {
        TheoremCheck {
            name: "fabricated".to_string(),
            span: Span::default(),
            proposition: qpt::Prop::True,
            context: qpt::Context::new(),
            proof: None,
            status: VerificationStatus::Invalid,
            kernel_error: Some(error),
            events: Vec::new(),
            module: crate::hir::ModuleId(0),
            diagnostics: Vec::new(),
        }
    }

    #[test]
    fn verified_explanation() {
        let explanation =
            explain_source("theorem identity(A: prop): A -> A { intro a: A { exact a; } }");
        assert_eq!(explanation.status, VerificationStatus::Verified);
        assert_eq!(explanation.category, ExplanationCategory::Verified);
        assert!(explanation.summary.contains("accepted"));
        assert!(
            explanation
                .details
                .iter()
                .any(|detail| detail.contains("formal")),
            "must not claim real-world truth of atoms: {:?}",
            explanation.details
        );
    }

    #[test]
    fn implication_failure_is_explained() {
        // The asserted proof establishes A, not A -> B.
        let explanation =
            explain_source("theorem t(A: prop, B: prop): A -> B { assume h: A; exact h; }");
        assert_eq!(explanation.status, VerificationStatus::Invalid);
        assert_eq!(
            explanation.category,
            ExplanationCategory::ImplicationFailure
        );
        assert!(explanation.suggestion.is_some());
    }

    #[test]
    fn conjunction_failure_is_explained() {
        let explanation =
            explain_source("theorem t(A: prop, B: prop): A && B { assume a: A; exact a; }");
        assert_eq!(explanation.status, VerificationStatus::Invalid);
        assert_eq!(
            explanation.category,
            ExplanationCategory::ConjunctionFailure
        );
    }

    #[test]
    fn disjunction_failure_is_explained() {
        let explanation =
            explain_source("theorem t(A: prop, B: prop): A || B { assume a: A; exact a; }");
        assert_eq!(explanation.status, VerificationStatus::Invalid);
        assert_eq!(
            explanation.category,
            ExplanationCategory::DisjunctionFailure
        );
    }

    #[test]
    fn falsehood_elimination_failure_is_explained() {
        // `absurd` needs `⊥`; the goal is `⊥` but the proof establishes `A`.
        let out =
            crate::test_support::analyze_one("theorem t(A: prop): false { assume a: A; exact a; }");
        let explanation = explain(&out.theorems[0], &out.sources[0], "main.q");
        assert_eq!(out.theorems[0].status, VerificationStatus::Invalid);
        assert_eq!(
            explanation.category,
            ExplanationCategory::FalsehoodElimination
        );
    }

    #[test]
    fn resource_limit_is_distinguished_from_invalidity() {
        let report = fabricated(KernelError::DepthLimitExceeded { limit: 8 });
        let explanation = explain(&report, "", "main.q");
        assert_eq!(explanation.category, ExplanationCategory::ResourceLimit);
        // The status is still whatever QPT reported - QRE never changes it.
        assert_eq!(explanation.status, VerificationStatus::Invalid);
        assert!(explanation.suggestion.as_deref().unwrap().contains("limit"));
    }

    #[test]
    fn assumption_failure_is_explained() {
        let explanation = explain_source("theorem t(A: prop): A { exact missing; }");
        assert_eq!(explanation.status, VerificationStatus::Unproven);
        assert_eq!(explanation.category, ExplanationCategory::AssumptionFailure);
        assert!(
            explanation
                .suggestion
                .as_deref()
                .unwrap()
                .contains("misspelled")
        );
    }

    #[test]
    fn unknown_proposition_is_an_elaboration_failure() {
        let explanation = explain_source("theorem t(A: prop): B -> B { intro b: B { exact b; } }");
        assert_eq!(explanation.status, VerificationStatus::Unproven);
        assert_eq!(
            explanation.category,
            ExplanationCategory::PropositionMismatch
        );
        assert!(explanation.suggestion.as_deref().unwrap().contains("prop"));
    }

    #[test]
    fn unproven_explanation() {
        let explanation = explain_source("theorem t(A: prop): A -> A { }");
        assert_eq!(explanation.status, VerificationStatus::Unproven);
        assert_eq!(explanation.category, ExplanationCategory::Unproven);
        assert!(explanation.suggestion.is_some());
    }

    #[test]
    fn shadowed_assumptions_preserve_context_order() {
        let out = crate::test_support::analyze_one(
            "theorem t(A: prop, B: prop): A -> B -> A { intro a: A { intro a: B { exact a; } } }",
        );
        let theorem = &out.theorems[0];
        let event = theorem
            .events
            .iter()
            .find(|event| event.assumption_names.len() == 2)
            .expect("an event under both assumptions");
        assert_eq!(
            event.assumption_names,
            vec!["a".to_string(), "a".to_string()]
        );
        assert_eq!(
            event.assumptions,
            vec![
                qpt::Prop::Atom("A".to_string()),
                qpt::Prop::Atom("B".to_string())
            ]
        );
        let explanation = explain(theorem, &out.sources[0], "main.q");
        assert_eq!(explanation.status, VerificationStatus::Invalid);
    }

    #[test]
    fn branch_local_assumptions_are_preserved() {
        let out = crate::test_support::analyze_one(
            "theorem t(A: prop, B: prop): A || B -> A || B { \
                 intro h: A || B { \
                     cases h { \
                         a: A => { left { exact a; } }, \
                         b: B => { right { exact b; } } \
                     } \
                 } \
             }",
        );
        assert_eq!(out.theorems[0].status, VerificationStatus::Verified);
        let left_events: Vec<_> = out.theorems[0]
            .events
            .iter()
            .filter(|event| event.assumption_names.iter().any(|name| name == "a"))
            .collect();
        assert!(!left_events.is_empty(), "left branch events recorded");
        for event in left_events {
            assert!(!event.assumption_names.iter().any(|name| name == "b"));
        }
    }

    #[test]
    fn failure_location_points_at_the_statement() {
        let source = "theorem t(A: prop): A { exact missing; }";
        let explanation = explain_source(source);
        let location = explanation.location.expect("location");
        let column = source.find("missing").unwrap() + 1;
        assert!(location.contains(&format!("1:{column}")), "{location}");
    }

    #[test]
    fn missing_provenance_falls_back_to_the_theorem_error() {
        // No events recorded, but the theorem-level kernel error is preserved.
        let report = fabricated(KernelError::ConclusionMismatch {
            expected: qpt::Prop::Atom("A".to_string()),
            actual: qpt::Prop::Atom("B".to_string()),
        });
        let explanation = explain(&report, "theorem t(A: prop): A { }", "main.q");
        assert_eq!(explanation.status, VerificationStatus::Invalid);
        assert!(
            explanation
                .details
                .iter()
                .any(|detail| detail.contains("no proof statement"))
        );
        assert!(explanation.summary.contains("rejected"));
    }

    #[test]
    fn explanations_are_deterministic() {
        let source = "theorem t(A: prop): A && A { assume a: A; exact a; }";
        assert_eq!(explain_source(source), explain_source(source));
    }

    #[test]
    fn contract_explanations_copy_the_status_and_are_deterministic() {
        for (source, expected) in [
            (
                "fn f(a: Bool) requires a ensures a { }",
                ExplanationCategory::Verified,
            ),
            (
                "fn f(a: Bool, b: Bool) ensures b { }",
                ExplanationCategory::Unproven,
            ),
            (
                "fn f() ensures false { }",
                ExplanationCategory::ContractRefuted,
            ),
        ] {
            let out = crate::test_support::analyze_one(source);
            let obligation = &out.contracts[0];
            let first = explain_contract(obligation, &out.sources[0], "main.q");
            let second = explain_contract(obligation, &out.sources[0], "main.q");
            assert_eq!(first, second);
            // The status is exactly the report's, never reassigned.
            assert_eq!(first.status, obligation.status);
            assert_eq!(first.category, expected, "{source}: {}", first.render());
        }
    }

    fn fabricated_contract(
        status: VerificationStatus,
        kernel_error: Option<KernelError>,
        refuted: bool,
    ) -> ContractObligation {
        ContractObligation {
            function: "f".to_string(),
            module: crate::hir::ModuleId(0),
            kind: crate::sema::contracts::ContractKind::Ensures,
            index: 0,
            span: crate::diag::Span::default(),
            expression: "b".to_string(),
            assumptions: Vec::new(),
            context: qpt::Context::new(),
            goal: qpt::Prop::Atom("b".to_string()),
            status,
            kernel_error,
            proof: None,
            refuted,
            vacuous: false,
            countermodel: None,
            call_site: None,
        }
    }

    #[test]
    fn qre_cannot_change_contract_statuses() {
        for source in [
            "fn f(a: Bool) requires a ensures a { }",
            "fn f(a: Bool, b: Bool) ensures b { }",
            "fn f() ensures false { }",
        ] {
            let out = crate::test_support::analyze_one(source);
            for obligation in &out.contracts {
                let explanation = explain_contract(obligation, &out.sources[0], "main.q");
                // Copied, never upgraded or downgraded.
                assert_eq!(explanation.status, obligation.status);
            }
        }
    }

    #[test]
    fn rejected_proofs_and_refutations_are_explained_differently() {
        let rejected = explain_contract(
            &fabricated_contract(
                VerificationStatus::Unproven,
                Some(KernelError::UnknownAssumption {
                    index: 0,
                    context_len: 0,
                }),
                false,
            ),
            "",
            "main.q",
        );
        assert_eq!(rejected.status, VerificationStatus::Unproven);
        assert!(!rejected.summary.contains("accepted a refutation"));
        assert!(
            rejected
                .details
                .iter()
                .any(|detail| detail.contains("not evidence of invalidity")),
            "{:?}",
            rejected.details
        );

        let refuted = explain_contract(
            &fabricated_contract(VerificationStatus::Invalid, None, true),
            "",
            "main.q",
        );
        assert_eq!(refuted.status, VerificationStatus::Invalid);
        assert!(
            refuted.summary.contains("refutation"),
            "{}",
            refuted.summary
        );
    }

    #[test]
    fn call_site_explanations_are_deterministic_and_copy_the_status() {
        let out = crate::test_support::analyze_one(
            "fn positive(value: Int) requires value > 0 { } \
             fn main() { let x = 5; if x > 0 { positive(x); }; positive(x); }",
        );
        let calls: Vec<_> = out
            .contracts
            .iter()
            .filter(|obligation| obligation.call_site.is_some())
            .collect();
        assert_eq!(calls.len(), 2);
        for obligation in calls {
            let first = explain_contract(obligation, &out.sources[0], "main.q");
            let second = explain_contract(obligation, &out.sources[0], "main.q");
            assert_eq!(first, second);
            assert_eq!(first.status, obligation.status);
            assert!(
                first.subject.contains("call to `positive`"),
                "{}",
                first.subject
            );
            assert!(
                first
                    .details
                    .iter()
                    .any(|detail| detail.contains("precondition declared at")),
                "{:?}",
                first.details
            );
        }
    }

    #[test]
    fn vacuous_outcomes_are_explained() {
        let out =
            crate::test_support::analyze_one("fn f(a: Bool) requires a requires !a ensures a { }");
        let explanation = explain_contract(&out.contracts[0], &out.sources[0], "main.q");
        assert_eq!(explanation.status, VerificationStatus::Verified);
        assert!(
            explanation
                .details
                .iter()
                .any(|detail| detail.contains("vacuous")),
            "{:?}",
            explanation.details
        );
    }

    #[test]
    fn contract_explanations_report_countermodels_but_never_authorize() {
        let out = crate::test_support::analyze_one("fn f(a: Bool, b: Bool) ensures b { }");
        let explanation = explain_contract(&out.contracts[0], &out.sources[0], "main.q");
        assert_eq!(explanation.status, VerificationStatus::Unproven);
        assert!(!explanation.summary.contains("accepted"));
        assert!(
            explanation
                .details
                .iter()
                .any(|detail| detail.contains("countermodel"))
        );
        assert!(explanation.suggestion.is_some());
    }

    #[test]
    fn qre_copies_the_status_and_cannot_authorize() {
        for source in [
            "theorem ok(A: prop): A -> A { intro a: A { exact a; } }",
            "theorem bad(A: prop): A && A { assume a: A; exact a; }",
            "theorem missing(A: prop): A -> A { }",
        ] {
            let out = crate::test_support::analyze_one(source);
            let before = out.theorems[0].status;
            let explanation = explain(&out.theorems[0], &out.sources[0], "main.q");
            // The report is untouched (`explain` takes it by reference) and the
            // explanation carries exactly the reported status.
            assert_eq!(out.theorems[0].status, before);
            assert_eq!(explanation.status, before);
            if before != VerificationStatus::Verified {
                assert_ne!(explanation.category, ExplanationCategory::Verified);
            }
        }
    }
}
