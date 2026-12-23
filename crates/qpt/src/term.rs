//! Explicit proof terms of the QPT kernel.
//!
//! Every constructor corresponds to exactly one inference rule. The kernel
//! checks these terms; it never trusts a boolean "valid" flag, an explanation,
//! or any external metadata - the term carries none.

use std::fmt;

/// A proof term.
///
/// Assumption references use de Bruijn indices: `Var(0)` is the most recently
/// introduced assumption, `Var(1)` the one before it, and so on. Indices are
/// stable structural identities, so duplicate proposition names can never make
/// a reference ambiguous; shadowing means "nearest assumption wins".
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Term {
    /// Assumption from the context (`n`-th enclosing binder, 0 = innermost).
    Var(u32),
    /// `⊤`-introduction.
    TrueIntro,
    /// `⊥`-elimination: from a proof of `⊥`, any proposition follows.
    FalseElim(Box<Term>),
    /// `∧`-introduction.
    AndIntro(Box<Term>, Box<Term>),
    /// `∧`-elimination, first component.
    AndElimLeft(Box<Term>),
    /// `∧`-elimination, second component.
    AndElimRight(Box<Term>),
    /// `∨`-introduction, left injection.
    OrIntroLeft(Box<Term>),
    /// `∨`-introduction, right injection.
    OrIntroRight(Box<Term>),
    /// `∨`-elimination: `OrElim(disjunction, left_branch, right_branch)`.
    OrElim(Box<Term>, Box<Term>, Box<Term>),
    /// `→`-introduction: proves `A → B` from a body checked under `A`.
    ImpIntro(Box<Term>),
    /// `→`-elimination (modus ponens).
    ImpElim(Box<Term>, Box<Term>),
}

impl Term {
    /// Short constructor name, for diagnostics.
    pub fn kind_name(&self) -> &'static str {
        match self {
            Term::Var(_) => "assumption",
            Term::TrueIntro => "truth introduction",
            Term::FalseElim(_) => "falsehood elimination",
            Term::AndIntro(..) => "conjunction introduction",
            Term::AndElimLeft(_) => "conjunction elimination (left)",
            Term::AndElimRight(_) => "conjunction elimination (right)",
            Term::OrIntroLeft(_) => "disjunction introduction (left)",
            Term::OrIntroRight(_) => "disjunction introduction (right)",
            Term::OrElim(..) => "disjunction elimination",
            Term::ImpIntro(_) => "implication introduction",
            Term::ImpElim(..) => "implication elimination",
        }
    }

    /// Structural depth; used for resource accounting.
    pub fn depth(&self) -> usize {
        let children: Vec<&Term> = match self {
            Term::Var(_) | Term::TrueIntro => Vec::new(),
            Term::FalseElim(proof)
            | Term::AndElimLeft(proof)
            | Term::AndElimRight(proof)
            | Term::OrIntroLeft(proof)
            | Term::OrIntroRight(proof)
            | Term::ImpIntro(proof) => vec![proof],
            Term::AndIntro(left, right) | Term::ImpElim(left, right) => vec![left, right],
            Term::OrElim(disjunction, left, right) => vec![disjunction, left, right],
        };
        1 + children
            .iter()
            .map(|child| child.depth())
            .max()
            .unwrap_or(0)
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Term::Var(index) => write!(f, "#{index}"),
            Term::TrueIntro => f.write_str("⊤I"),
            Term::FalseElim(proof) => write!(f, "⊥E({proof})"),
            Term::AndIntro(left, right) => write!(f, "∧I({left}, {right})"),
            Term::AndElimLeft(pair) => write!(f, "∧E₁({pair})"),
            Term::AndElimRight(pair) => write!(f, "∧E₂({pair})"),
            Term::OrIntroLeft(proof) => write!(f, "∨I₁({proof})"),
            Term::OrIntroRight(proof) => write!(f, "∨I₂({proof})"),
            Term::OrElim(disjunction, left, right) => {
                write!(f, "∨E({disjunction}, {left}, {right})")
            }
            Term::ImpIntro(body) => write!(f, "→I({body})"),
            Term::ImpElim(function, argument) => write!(f, "→E({function}, {argument})"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn depth_is_structural() {
        let term = Term::ImpIntro(Box::new(Term::ImpElim(
            Box::new(Term::Var(0)),
            Box::new(Term::AndIntro(
                Box::new(Term::TrueIntro),
                Box::new(Term::Var(1)),
            )),
        )));
        assert_eq!(term.depth(), 4);
        assert_eq!(term.kind_name(), "implication introduction");
    }
}
