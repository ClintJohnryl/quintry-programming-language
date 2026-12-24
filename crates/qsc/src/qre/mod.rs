//! QRE - the Quintry Reasoning Engine (M11).
//!
//! QRE turns structured verification results into deterministic explanations
//! and repair suggestions. It is **outside the trusted computing base**:
//!
//! - It never authorizes a proof, assigns a status, or changes a result.
//! - It only consumes what the elaborator and the QPT kernel already produced.
//! - The QPT kernel remains the sole authority on proof validity.
//!
//! An explanation's status is copied from the theorem report, never computed
//! here: QRE cannot turn `UNPROVEN` into `VERIFIED`, nor an elaboration
//! failure into a kernel rejection.

pub mod explain;
pub mod suggest;

use crate::sema::elaborate::TheoremCheck;

/// The kind of situation an explanation addresses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ExplanationCategory {
    /// The kernel accepted the proof.
    Verified,
    /// No proof was supplied.
    Unproven,
    /// The proof could not be translated into a kernel term.
    ElaborationFailure,
    /// The kernel required or established an implication.
    ImplicationFailure,
    /// The kernel required or established a conjunction.
    ConjunctionFailure,
    /// The kernel required or established a disjunction.
    DisjunctionFailure,
    /// QPT proved that a contract's postcondition cannot hold.
    ContractRefuted,
    /// The proof and the goal are different propositions.
    PropositionMismatch,
    /// An assumption name or index could not be resolved.
    AssumptionFailure,
    /// Falsehood elimination failed.
    FalsehoodElimination,
    /// The kernel's recursion limit was reached.
    ResourceLimit,
}

impl ExplanationCategory {
    pub fn as_str(self) -> &'static str {
        match self {
            ExplanationCategory::Verified => "verified",
            ExplanationCategory::Unproven => "unproven",
            ExplanationCategory::ElaborationFailure => "elaboration-failure",
            ExplanationCategory::ImplicationFailure => "implication-failure",
            ExplanationCategory::ConjunctionFailure => "conjunction-failure",
            ExplanationCategory::DisjunctionFailure => "disjunction-failure",
            ExplanationCategory::ContractRefuted => "contract-refuted",
            ExplanationCategory::PropositionMismatch => "proposition-mismatch",
            ExplanationCategory::AssumptionFailure => "assumption-failure",
            ExplanationCategory::FalsehoodElimination => "falsehood-elimination",
            ExplanationCategory::ResourceLimit => "resource-limit",
        }
    }
}

/// A deterministic explanation of one theorem's verification result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Explanation {
    /// Copied from the report; QRE never assigns it.
    pub status: qpt::VerificationStatus,
    /// The explained subject: a theorem name or a function contract.
    pub subject: String,
    pub category: ExplanationCategory,
    pub summary: String,
    /// Structured context (expected/actual/assumptions/rule details).
    pub details: Vec<String>,
    /// Rendered source location of the relevant statement, when known.
    pub location: Option<String>,
    /// A conservative suggestion, never a guaranteed fix.
    pub suggestion: Option<String>,
}

impl Explanation {
    /// Stable multi-line rendering used by the CLI.
    pub fn render(&self) -> String {
        let mut text = format!(
            "explanation[{}]: {} ({})\n",
            self.category.as_str(),
            self.subject,
            self.status
        );
        if let Some(location) = &self.location {
            text.push_str(&format!("  at {location}\n"));
        }
        text.push_str(&format!("  {}\n", self.summary));
        for detail in &self.details {
            text.push_str(&format!("  - {detail}\n"));
        }
        if let Some(suggestion) = &self.suggestion {
            text.push_str(&format!("  suggestion (not verified): {suggestion}\n"));
        }
        text
    }
}

/// Explains a theorem verification result.
///
/// Pure function of the report: it cannot change the status or authorize
/// anything. `source` and `file` are used only to render locations.
pub fn explain(theorem: &TheoremCheck, source: &str, file: &str) -> Explanation {
    explain::explain(theorem, source, file)
}

/// Explains a contract obligation. Like [`explain`], it only reads the
/// report: the status is copied and can never be changed here.
pub fn explain_contract(
    obligation: &crate::sema::contracts::ContractObligation,
    source: &str,
    file: &str,
) -> Explanation {
    explain::explain_contract(obligation, source, file)
}
