//! Propositions of the QPT kernel.

use std::fmt;

/// A proposition of the kernel's logic.
///
/// Propositions are syntactic objects, not host-language boolean values: a
/// proposition is something that may or may not have a proof.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Prop {
    /// `⊤`
    True,
    /// `⊥`
    False,
    /// An opaque atomic proposition with a stable name.
    ///
    /// Atoms carry no theory in the kernel: two atoms are equal exactly when
    /// their names are equal, and no rule proves one from anything else. The
    /// elaborator resolves names through an explicit proposition environment
    /// before they reach the kernel.
    Atom(String),
    /// `A ∧ B`
    And(Box<Prop>, Box<Prop>),
    /// `A ∨ B`
    Or(Box<Prop>, Box<Prop>),
    /// `A → B`
    Imp(Box<Prop>, Box<Prop>),
}

impl Prop {
    pub fn and(left: Prop, right: Prop) -> Prop {
        Prop::And(Box::new(left), Box::new(right))
    }

    pub fn or(left: Prop, right: Prop) -> Prop {
        Prop::Or(Box::new(left), Box::new(right))
    }

    pub fn imp(antecedent: Prop, consequent: Prop) -> Prop {
        Prop::Imp(Box::new(antecedent), Box::new(consequent))
    }

    /// Structural depth; used by tests and resource accounting.
    pub fn depth(&self) -> usize {
        match self {
            Prop::True | Prop::False | Prop::Atom(_) => 1,
            Prop::And(left, right) | Prop::Or(left, right) | Prop::Imp(left, right) => {
                1 + left.depth().max(right.depth())
            }
        }
    }
}

impl fmt::Display for Prop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Prop::True => f.write_str("⊤"),
            Prop::False => f.write_str("⊥"),
            Prop::Atom(name) => f.write_str(name),
            Prop::And(left, right) => write!(f, "({left} ∧ {right})"),
            Prop::Or(left, right) => write!(f, "({left} ∨ {right})"),
            Prop::Imp(antecedent, consequent) => write!(f, "({antecedent} → {consequent})"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constructors_and_depth() {
        let prop = Prop::imp(
            Prop::and(Prop::True, Prop::False),
            Prop::or(Prop::True, Prop::True),
        );
        assert_eq!(prop.depth(), 3);
        assert_eq!(prop.to_string(), "((⊤ ∧ ⊥) → (⊤ ∨ ⊤))");
    }

    #[test]
    fn atoms_are_identified_by_name() {
        assert_eq!(Prop::Atom("P".to_string()), Prop::Atom("P".to_string()));
        assert_ne!(Prop::Atom("P".to_string()), Prop::Atom("Q".to_string()));
        assert_ne!(Prop::Atom("P".to_string()), Prop::True);
        assert_eq!(Prop::Atom("P".to_string()).to_string(), "P");
    }
}
