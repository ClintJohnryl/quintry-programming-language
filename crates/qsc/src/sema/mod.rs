//! Semantic analysis: name resolution, HIR lowering and type checking.
//!
//! Pipeline for one compilation:
//!
//! ```text
//! entry file ──▶ load module tree (lex + parse every module)
//!            ──▶ register declarations in module scopes
//!            ──▶ resolve `use` imports
//!            ──▶ resolve type signatures
//!            ──▶ check bodies, building typed HIR
//!            ──▶ SemaOutput { hir, diagnostics, sources }
//! ```
//!
//! The parser is not involved in any semantic decision; it only produced the
//! AST consumed here.

pub mod contracts;
pub mod elaborate;
pub mod exhaustiveness;
pub mod infer;
pub mod mono;
pub mod resolve;
pub mod typeck;

use std::path::Path;

use crate::diag::Diag;
use crate::hir::{HirProgram, ModuleId};

/// Reads module sources. The CLI uses the filesystem; tests use an in-memory
/// map, which keeps module tests hermetic.
pub trait SourceProvider {
    fn read(&mut self, path: &Path) -> Result<String, String>;
}

/// A diagnostic attributed to the module whose source it points into.
#[derive(Clone, Debug)]
pub struct SemaDiagnostic {
    pub module: ModuleId,
    pub diag: Diag,
}

pub struct SemaOutput {
    pub hir: HirProgram,
    pub diagnostics: Vec<SemaDiagnostic>,
    /// Source text indexed by [`ModuleId`].
    pub sources: Vec<String>,
    /// Per-theorem verification results (consumed by QRE).
    pub theorems: Vec<crate::sema::elaborate::TheoremCheck>,
    /// Contract verification obligations (consumed by QRE).
    pub contracts: Vec<crate::sema::contracts::ContractObligation>,
}

/// Runs the full semantic pipeline on `entry_path`.
pub fn analyze(entry_path: &Path, provider: &mut dyn SourceProvider) -> SemaOutput {
    let resolved = resolve::resolve(entry_path, provider);
    let sources = resolved
        .resolution
        .modules
        .iter()
        .map(|module| module.source.clone())
        .collect();
    let checked = typeck::check(&resolved.resolution, resolved.diagnostics);
    SemaOutput {
        hir: checked.hir,
        diagnostics: checked.diagnostics,
        sources,
        theorems: checked.theorems,
        contracts: checked.contracts,
    }
}
