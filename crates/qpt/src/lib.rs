//! QPT - the Quintry Proof Theory trusted kernel.
//!
//! QPT independently verifies proof objects against explicitly defined
//! inference rules. The central principle:
//!
//! > The proof kernel decides validity. The reasoning engine explains it.
//! > AI proposes proofs but never determines whether they are correct.
//!
//! # Trusted computing base
//!
//! The trusted core is this crate: [`Prop`], [`Term`], [`Context`] and the
//! checker in [`kernel`]. It has:
//!
//! - no dependencies (not even a parser),
//! - no `unsafe` code (`#![forbid(unsafe_code)]`),
//! - no network, filesystem or process access,
//! - no AI or external proof service: a proof is accepted only because the
//!   proof term satisfies the inference rules,
//! - deterministic checking with an explicit recursion limit.
//!
//! Everything else - parsing, elaboration, diagnostics, explanations - lives
//! outside the kernel and cannot authorize a proof.
//!
//! # Logical foundation
//!
//! Intuitionistic natural deduction over `⊤`, `⊥`, `∧`, `∨`, `→`, with the
//! judgment `Γ ⊢ p` ("under the assumptions in context `Γ`, proposition `p`
//! has a valid proof"). Proofs are explicit proof terms; see [`Term`].
//! Propositions are *not* host boolean expressions: `docs/QPT.md` documents
//! the distinction between propositions, proofs, assumptions, obligations and
//! failed attempts.

#![forbid(unsafe_code)]

pub mod kernel;
pub mod prop;
pub mod term;

pub use kernel::{Context, ExpectedShape, KernelError, Limits, check, verify};
pub use prop::Prop;
pub use term::Term;

/// The three verification outcomes. Missing proofs are never "invalid".
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VerificationStatus {
    /// The trusted kernel accepted a proof object.
    Verified,
    /// A proof object was provided but the kernel rejected it.
    Invalid,
    /// No accepted proof is available (including "no proof provided").
    Unproven,
}

impl VerificationStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            VerificationStatus::Verified => "VERIFIED",
            VerificationStatus::Invalid => "INVALID",
            VerificationStatus::Unproven => "UNPROVEN",
        }
    }
}

impl std::fmt::Display for VerificationStatus {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Result of [`verify`]: a status plus the kernel error, if any.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerificationResult {
    pub status: VerificationStatus,
    pub error: Option<KernelError>,
}
