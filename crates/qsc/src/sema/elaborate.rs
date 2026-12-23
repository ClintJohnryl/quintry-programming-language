//! Elaboration of QPT propositions and proofs (M10).
//!
//! Translates source-level propositions and proof statements into the
//! kernel's [`qpt::Prop`] and [`qpt::Term`].
//!
//! **Elaboration is not verification.** Success here says nothing about
//! validity; only the kernel decides that. The elaborator is outside the
//! trusted computing base and cannot mark anything verified.
//!
//! # Context translation
//!
//! Source assumptions are named, but names are not identities: the
//! elaborator resolves a name to the *nearest* enclosing assumption
//! (shadowing) and converts it into the kernel's de Bruijn index
//! (`0` = innermost). Nested `intro` and `cases` blocks push assumptions and
//! restore the context afterwards.
//!
//! # Proposition environment
//!
//! Atomic proposition names must be declared as theorem parameters of type
//! `prop`: `theorem t(A: prop, B: prop): A -> A { ... }`. Undeclared names are
//! diagnostics. Host-language expressions are never interpreted as
//! propositions.

use qpt::{Prop, Term, VerificationStatus};

use crate::ast::{Item, ProofBlock, ProofStmt, PropExpr, PropExprKind, TheoremDecl, TypeExprKind};
use crate::diag::{Diag, Span};

/// Outcome of elaborating and checking one theorem.
pub struct TheoremCheck {
    pub name: String,
    pub span: Span,
    pub proposition: Prop,
    /// Assumptions introduced by top-level `assume` statements.
    pub context: qpt::Context,
    /// The elaborated proof, when one was produced.
    pub proof: Option<Term>,
    pub status: VerificationStatus,
    pub kernel_error: Option<qpt::KernelError>,
    /// Every concluded proof statement with its source span, goal, term and
    /// the assumptions active at that point. This is provenance for QRE -
    /// the kernel never sees it.
    pub events: Vec<ProofEvent>,
    /// Module the theorem was declared in (used by QRE to render locations).
    pub module: crate::hir::ModuleId,
    pub diagnostics: Vec<Diag>,
}

/// Source provenance of one elaborated proof statement.
#[derive(Clone, Debug)]
pub struct ProofEvent {
    /// Span of the concluding statement.
    pub span: Span,
    /// Proposition the statement had to establish.
    pub goal: Prop,
    /// Elaborated kernel term.
    pub term: Term,
    /// Active assumptions, outermost first.
    pub assumptions: Vec<Prop>,
    /// Names of the active assumptions (parallel to `assumptions`).
    pub assumption_names: Vec<String>,
}

/// Elaborates a theorem and submits its proof to the kernel.
pub fn check_theorem(decl: &TheoremDecl, module: crate::hir::ModuleId) -> TheoremCheck {
    let mut elaborator = Elaborator {
        atoms: Vec::new(),
        diagnostics: Vec::new(),
        events: Vec::new(),
    };
    for param in &decl.params {
        if is_prop_type(&param.ty) {
            if elaborator.atoms.contains(&param.name.name) {
                elaborator.error(
                    "E1002",
                    param.name.span,
                    format!("duplicate proposition parameter `{}`", param.name.name),
                );
            } else {
                elaborator.atoms.push(param.name.name.clone());
            }
        } else {
            elaborator.error(
                "E1002",
                param.ty.span,
                "theorem parameters must have type `prop` (atomic propositions)",
            );
        }
    }

    let proposition = elaborator.elaborate_prop(&decl.proposition);
    let mut context = Vec::new();
    let proof = elaborator.elaborate_block(&decl.proof, &mut context, &proposition);
    let kernel_context =
        qpt::Context::from_assumptions(context.into_iter().map(|(_, prop)| prop).collect());

    let (status, kernel_error) = match &proof {
        None => (VerificationStatus::Unproven, None),
        Some(term) => {
            let elaboration_failed = elaborator
                .diagnostics
                .iter()
                .any(|diag| diag.severity == crate::diag::Severity::Error);
            if elaboration_failed {
                // Elaboration errors can make the proposition meaningless
                // (e.g. an undeclared atom); never submit such a proof.
                (VerificationStatus::Unproven, None)
            } else {
                let result = qpt::verify(
                    &kernel_context,
                    &proposition,
                    Some(term),
                    qpt::Limits::default(),
                );
                if let Some(error) = &result.error {
                    elaborator.error(
                        "E1006",
                        decl.proof.span,
                        format!("QPT rejected the proof: {error}"),
                    );
                }
                (result.status, result.error)
            }
        }
    };

    TheoremCheck {
        name: decl.name.name.clone(),
        span: decl.span,
        proposition,
        context: kernel_context,
        proof,
        status,
        kernel_error,
        events: elaborator.events,
        module,
        diagnostics: elaborator.diagnostics,
    }
}

fn is_prop_type(ty: &crate::ast::TypeExpr) -> bool {
    matches!(&ty.kind, TypeExprKind::Path { name, generics } if name.name == "prop" && generics.is_empty())
}

struct Elaborator {
    atoms: Vec<String>,
    diagnostics: Vec<Diag>,
    events: Vec<ProofEvent>,
}

impl Elaborator {
    fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics.push(Diag::error(code, span, message));
    }

    fn elaborate_prop(&mut self, expr: &PropExpr) -> Prop {
        match &expr.kind {
            PropExprKind::True => Prop::True,
            PropExprKind::False => Prop::False,
            PropExprKind::Atom(ident) => {
                if !self.atoms.contains(&ident.name) {
                    self.error(
                        "E1001",
                        ident.span,
                        format!(
                            "unknown proposition `{}`: declare it as a theorem parameter of type `prop`",
                            ident.name
                        ),
                    );
                }
                Prop::Atom(ident.name.clone())
            }
            PropExprKind::And(left, right) => {
                Prop::and(self.elaborate_prop(left), self.elaborate_prop(right))
            }
            PropExprKind::Or(left, right) => {
                Prop::or(self.elaborate_prop(left), self.elaborate_prop(right))
            }
            PropExprKind::Imp(left, right) => {
                Prop::imp(self.elaborate_prop(left), self.elaborate_prop(right))
            }
        }
    }

    /// Elaborates a proof block against a goal.
    ///
    /// `assume` statements extend the context; the block's proof is produced
    /// by its single concluding statement.
    fn elaborate_block(
        &mut self,
        block: &ProofBlock,
        context: &mut Vec<(String, Prop)>,
        goal: &Prop,
    ) -> Option<Term> {
        let mut term = None;
        let mut saw_conclusion = false;
        for statement in &block.statements {
            if saw_conclusion {
                self.error("E1005", statement.span(), "unreachable proof step");
                break;
            }
            match statement {
                ProofStmt::Assume {
                    name, proposition, ..
                } => {
                    let prop = self.elaborate_prop(proposition);
                    context.push((name.name.clone(), prop));
                }
                other => {
                    saw_conclusion = true;
                    term = self.conclude(other, context, goal);
                    if let Some(concluded) = &term {
                        // Provenance for QRE: never seen by the kernel.
                        self.events.push(ProofEvent {
                            span: other.span(),
                            goal: goal.clone(),
                            term: concluded.clone(),
                            assumptions: context.iter().map(|(_, prop)| prop.clone()).collect(),
                            assumption_names: context
                                .iter()
                                .map(|(name, _)| name.clone())
                                .collect(),
                        });
                    }
                }
            }
        }
        if !saw_conclusion && !block.statements.is_empty() {
            self.error(
                "E1005",
                block.span,
                "this proof block does not conclude with a proof",
            );
        }
        term
    }

    /// Reports an empty child block that produced no proof.
    fn require(&mut self, term: Option<Term>, block: &ProofBlock) -> Option<Term> {
        if term.is_none() && block.statements.is_empty() {
            self.error("E1005", block.span, "expected a proof in this block");
        }
        term
    }

    /// Resolves an assumption name to a kernel de Bruijn index and its
    /// proposition. The nearest binding wins.
    fn lookup(
        &mut self,
        context: &[(String, Prop)],
        name: &crate::ast::Ident,
    ) -> Option<(u32, Prop)> {
        match context.iter().rposition(|(bound, _)| *bound == name.name) {
            Some(position) => Some((
                (context.len() - 1 - position) as u32,
                context[position].1.clone(),
            )),
            None => {
                self.error(
                    "E1003",
                    name.span,
                    format!("unknown proof assumption `{}`", name.name),
                );
                None
            }
        }
    }

    fn conclude(
        &mut self,
        statement: &ProofStmt,
        context: &mut Vec<(String, Prop)>,
        goal: &Prop,
    ) -> Option<Term> {
        match statement {
            ProofStmt::Assume { .. } => unreachable!("assume is handled by elaborate_block"),
            ProofStmt::Exact { name, .. } => self
                .lookup(context, name)
                .map(|(index, _)| Term::Var(index)),
            ProofStmt::Intro {
                name,
                proposition,
                body,
                span,
            } => {
                let antecedent = self.elaborate_prop(proposition);
                let Prop::Imp(goal_antecedent, goal_consequent) = goal else {
                    self.error(
                        "E1004",
                        *span,
                        format!("`intro` needs an implication goal, but the goal is `{goal}`"),
                    );
                    context.push((name.name.clone(), antecedent));
                    self.elaborate_block(body, context, goal);
                    context.pop();
                    return None;
                };
                if **goal_antecedent != antecedent {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "the introduced assumption has type `{antecedent}`, but the goal requires `{goal_antecedent}`"
                        ),
                    );
                }
                let consequent = (**goal_consequent).clone();
                context.push((name.name.clone(), antecedent));
                let raw = self.elaborate_block(body, context, &consequent);
                context.pop();
                let body_term = self.require(raw, body);
                body_term.map(|term| Term::ImpIntro(Box::new(term)))
            }
            ProofStmt::Apply {
                function,
                argument,
                span,
            } => {
                let (function_index, function_prop) = self.lookup(context, function)?;
                let Prop::Imp(antecedent, consequent) = function_prop else {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "`apply` needs a function, but `{}` has type `{function_prop}`",
                            function.name
                        ),
                    );
                    return None;
                };
                if *consequent != *goal {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "applying `{}` yields `{consequent}`, but the goal is `{goal}`",
                            function.name
                        ),
                    );
                }
                let (argument_index, argument_prop) = self.lookup(context, argument)?;
                if argument_prop != *antecedent {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "`{}` has type `{argument_prop}`, but `{}` expects `{antecedent}`",
                            argument.name, function.name
                        ),
                    );
                }
                Some(Term::ImpElim(
                    Box::new(Term::Var(function_index)),
                    Box::new(Term::Var(argument_index)),
                ))
            }
            ProofStmt::Split { left, right, span } => {
                let Prop::And(left_goal, right_goal) = goal else {
                    self.error(
                        "E1004",
                        *span,
                        format!("`split` needs a conjunction goal, but the goal is `{goal}`"),
                    );
                    self.elaborate_block(left, context, goal);
                    self.elaborate_block(right, context, goal);
                    return None;
                };
                let left_goal = (**left_goal).clone();
                let right_goal = (**right_goal).clone();
                let raw_left = self.elaborate_block(left, context, &left_goal);
                let raw_right = self.elaborate_block(right, context, &right_goal);
                let left_term = self.require(raw_left, left);
                let right_term = self.require(raw_right, right);
                match (left_term, right_term) {
                    (Some(left), Some(right)) => {
                        Some(Term::AndIntro(Box::new(left), Box::new(right)))
                    }
                    _ => None,
                }
            }
            ProofStmt::First { name, span } => {
                let (index, prop) = self.lookup(context, name)?;
                let Prop::And(left, _right) = &prop else {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "`first` needs a conjunction, but `{}` has type `{prop}`",
                            name.name
                        ),
                    );
                    return None;
                };
                if **left != *goal {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "the first component of `{}` is `{left}`, but the goal is `{goal}`",
                            name.name
                        ),
                    );
                }
                Some(Term::AndElimLeft(Box::new(Term::Var(index))))
            }
            ProofStmt::Second { name, span } => {
                let (index, prop) = self.lookup(context, name)?;
                let Prop::And(_left, right) = &prop else {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "`second` needs a conjunction, but `{}` has type `{prop}`",
                            name.name
                        ),
                    );
                    return None;
                };
                if **right != *goal {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "the second component of `{}` is `{right}`, but the goal is `{goal}`",
                            name.name
                        ),
                    );
                }
                Some(Term::AndElimRight(Box::new(Term::Var(index))))
            }
            ProofStmt::Left { body, span } => {
                let Prop::Or(left_goal, _right_goal) = goal else {
                    self.error(
                        "E1004",
                        *span,
                        format!("`left` needs a disjunction goal, but the goal is `{goal}`"),
                    );
                    self.elaborate_block(body, context, goal);
                    return None;
                };
                let left_goal = (**left_goal).clone();
                let raw = self.elaborate_block(body, context, &left_goal);
                self.require(raw, body)
                    .map(|term| Term::OrIntroLeft(Box::new(term)))
            }
            ProofStmt::Right { body, span } => {
                let Prop::Or(_left_goal, right_goal) = goal else {
                    self.error(
                        "E1004",
                        *span,
                        format!("`right` needs a disjunction goal, but the goal is `{goal}`"),
                    );
                    self.elaborate_block(body, context, goal);
                    return None;
                };
                let right_goal = (**right_goal).clone();
                let raw = self.elaborate_block(body, context, &right_goal);
                self.require(raw, body)
                    .map(|term| Term::OrIntroRight(Box::new(term)))
            }
            ProofStmt::Cases {
                scrutinee,
                left_name,
                left_proposition,
                left_body,
                right_name,
                right_proposition,
                right_body,
                span,
            } => {
                let (index, scrutinee_prop) = self.lookup(context, scrutinee)?;
                let left_prop = self.elaborate_prop(left_proposition);
                let right_prop = self.elaborate_prop(right_proposition);
                let Prop::Or(disjunction_left, disjunction_right) = &scrutinee_prop else {
                    self.error(
                        "E1004",
                        *span,
                        format!(
                            "`cases` needs a disjunction, but `{}` has type `{scrutinee_prop}`",
                            scrutinee.name
                        ),
                    );
                    return None;
                };
                if **disjunction_left != left_prop {
                    self.error(
                        "E1004",
                        left_proposition.span,
                        format!(
                            "the left case has type `{left_prop}`, but the disjunction's left side is `{disjunction_left}`"
                        ),
                    );
                }
                if **disjunction_right != right_prop {
                    self.error(
                        "E1004",
                        right_proposition.span,
                        format!(
                            "the right case has type `{right_prop}`, but the disjunction's right side is `{disjunction_right}`"
                        ),
                    );
                }
                context.push((left_name.name.clone(), left_prop));
                let raw_left = self.elaborate_block(left_body, context, goal);
                context.pop();
                context.push((right_name.name.clone(), right_prop));
                let raw_right = self.elaborate_block(right_body, context, goal);
                context.pop();
                let left_term = self.require(raw_left, left_body);
                let right_term = self.require(raw_right, right_body);
                match (left_term, right_term) {
                    (Some(left), Some(right)) => Some(Term::OrElim(
                        Box::new(Term::Var(index)),
                        Box::new(left),
                        Box::new(right),
                    )),
                    _ => None,
                }
            }
            ProofStmt::Trivial { span } => {
                if *goal != Prop::True {
                    self.error(
                        "E1004",
                        *span,
                        format!("`trivial` proves `⊤` only, but the goal is `{goal}`"),
                    );
                }
                Some(Term::TrueIntro)
            }
            ProofStmt::Absurd { name, span } => {
                let (index, prop) = self.lookup(context, name)?;
                if prop != Prop::False {
                    self.error(
                        "E1004",
                        *span,
                        format!("`absurd` needs `⊥`, but `{}` has type `{prop}`", name.name),
                    );
                }
                Some(Term::FalseElim(Box::new(Term::Var(index))))
            }
        }
    }
}

/// Parses a theorem from source and runs elaboration + kernel checking.
/// Test helper, also useful for the compiler driver.
pub fn check_theorem_source(source: &str) -> TheoremCheck {
    let lexed = crate::lexer::lex(source);
    let parsed = crate::parser::parse(source, &lexed.tokens);
    assert!(
        parsed.diagnostics.is_empty(),
        "parse errors: {:?}",
        parsed.diagnostics
    );
    let declaration = parsed
        .program
        .items
        .iter()
        .find_map(|item| match item {
            Item::Theorem(decl) => Some(decl),
            _ => None,
        })
        .expect("a theorem declaration");
    check_theorem(declaration, crate::hir::ModuleId(0))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn codes(check: &TheoremCheck) -> Vec<&'static str> {
        check.diagnostics.iter().map(|diag| diag.code).collect()
    }

    #[test]
    fn identity_is_verified() {
        let check =
            check_theorem_source("theorem identity(A: prop): A -> A { intro a: A { exact a; } }");
        assert!(check.diagnostics.is_empty(), "{:?}", check.diagnostics);
        assert_eq!(check.status, VerificationStatus::Verified);
    }

    #[test]
    fn conjunction_commutes() {
        let check = check_theorem_source(
            "theorem and_comm(A: prop, B: prop): (A && B) -> (B && A) { \
                 intro h: A && B { \
                     split { second(h); } { first(h); } \
                 } \
             }",
        );
        assert!(check.diagnostics.is_empty(), "{:?}", check.diagnostics);
        assert_eq!(check.status, VerificationStatus::Verified);
    }

    #[test]
    fn disjunction_commutes() {
        let check = check_theorem_source(
            "theorem or_comm(A: prop, B: prop): (A || B) -> (B || A) { \
                 intro h: A || B { \
                     cases h { \
                         a: A => { right { exact a; } }, \
                         b: B => { left { exact b; } } \
                     } \
                 } \
             }",
        );
        assert!(check.diagnostics.is_empty(), "{:?}", check.diagnostics);
        assert_eq!(check.status, VerificationStatus::Verified);
    }

    #[test]
    fn falsehood_elimination() {
        let check = check_theorem_source(
            "theorem ex_falso(A: prop): false -> A { intro f: false { absurd(f); } }",
        );
        assert!(check.diagnostics.is_empty(), "{:?}", check.diagnostics);
        assert_eq!(check.status, VerificationStatus::Verified);
    }

    #[test]
    fn implication_elimination() {
        let check = check_theorem_source(
            "theorem mp(A: prop, B: prop): (A -> B) -> A -> B { \
                 intro h: A -> B { \
                     intro a: A { \
                         apply h(a); \
                     } \
                 } \
             }",
        );
        assert!(check.diagnostics.is_empty(), "{:?}", check.diagnostics);
        assert_eq!(check.status, VerificationStatus::Verified);
    }

    #[test]
    fn shadowing_uses_the_nearest_assumption() {
        let check = check_theorem_source(
            "theorem shadow(A: prop): A -> A -> A { intro a: A { intro a: A { exact a; } } }",
        );
        assert_eq!(check.status, VerificationStatus::Verified);
    }

    #[test]
    fn missing_proof_is_unproven() {
        let check = check_theorem_source("theorem t(A: prop): A -> A { }");
        assert_eq!(check.status, VerificationStatus::Unproven);
    }

    #[test]
    fn kernel_rejection_is_invalid() {
        // `exact` does not compare types itself: the kernel is the authority.
        let check =
            check_theorem_source("theorem t(A: prop, B: prop): A { assume b: B; exact b; }");
        assert_eq!(check.status, VerificationStatus::Invalid);
        assert!(codes(&check).contains(&"E1006"), "{:?}", check.diagnostics);
        assert!(check.kernel_error.is_some());
    }

    #[test]
    fn unknown_proposition_is_rejected() {
        let check = check_theorem_source("theorem t(A: prop): B -> B { intro b: B { exact b; } }");
        assert!(codes(&check).contains(&"E1001"), "{:?}", check.diagnostics);
        assert_ne!(check.status, VerificationStatus::Verified);
    }

    #[test]
    fn unknown_assumption_is_rejected() {
        let check = check_theorem_source("theorem t(A: prop): A { exact missing; }");
        assert!(codes(&check).contains(&"E1003"), "{:?}", check.diagnostics);
        assert_eq!(check.status, VerificationStatus::Unproven);
    }

    #[test]
    fn non_prop_parameters_are_rejected() {
        let check = check_theorem_source("theorem t(a: Int): true { trivial; }");
        assert!(codes(&check).contains(&"E1002"), "{:?}", check.diagnostics);
    }

    #[test]
    fn duplicate_proposition_parameters_are_rejected() {
        let check =
            check_theorem_source("theorem t(A: prop, A: prop): A -> A { intro a: A { exact a; } }");
        assert!(codes(&check).contains(&"E1002"), "{:?}", check.diagnostics);
    }

    #[test]
    fn goal_shape_mismatch_is_reported() {
        let check = check_theorem_source("theorem t(A: prop): A { intro a: A { exact a; } }");
        assert!(codes(&check).contains(&"E1004"), "{:?}", check.diagnostics);
    }

    #[test]
    fn branch_assumptions_are_scoped() {
        // `b` is only in scope in the right branch; the left branch's use is an error.
        let check = check_theorem_source(
            "theorem t(A: prop, B: prop): A || B -> A || B { \
                 intro h: A || B { \
                     cases h { \
                         a: A => { exact b; }, \
                         b: B => { right { exact b; } } \
                     } \
                 } \
             }",
        );
        assert!(codes(&check).contains(&"E1003"), "{:?}", check.diagnostics);
        assert_ne!(check.status, VerificationStatus::Verified);
    }

    #[test]
    fn theorem_reports_carry_their_module() {
        let out = crate::test_support::analyze_files(&[
            (
                "main.q",
                "mod sub; theorem root(A: prop): A -> A { intro a: A { exact a; } }",
            ),
            (
                "sub.q",
                "theorem nested(A: prop): A -> A { intro a: A { exact a; } }",
            ),
        ]);
        let root = out
            .theorems
            .iter()
            .find(|theorem| theorem.name == "root")
            .expect("root theorem");
        let nested = out
            .theorems
            .iter()
            .find(|theorem| theorem.name == "nested")
            .expect("nested theorem");
        assert_eq!(root.module, crate::hir::ModuleId(0));
        assert_eq!(nested.module, crate::hir::ModuleId(1));
        // Source lookup through the reported module finds the declaration.
        assert!(out.sources[root.module.0 as usize].contains("theorem root"));
        assert!(out.sources[nested.module.0 as usize].contains("theorem nested"));
    }

    #[test]
    fn elaboration_errors_never_become_verified() {
        let check = check_theorem_source("theorem t(A: prop): A { exact missing; }");
        assert!(!check.diagnostics.is_empty());
        assert_ne!(check.status, VerificationStatus::Verified);
    }
}
