//! Helpers shared by unit tests.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use crate::mir::MirProgram;
use crate::mir::lower::lower;
use crate::mir::ownership::{OwnershipError, check_borrows, check_ownership};
use crate::sema::mono::{MonoLimits, monomorphize};
use crate::sema::{SemaOutput, SourceProvider, analyze};

pub struct MemoryProvider(pub HashMap<PathBuf, String>);

impl SourceProvider for MemoryProvider {
    fn read(&mut self, path: &Path) -> Result<String, String> {
        self.0
            .get(path)
            .cloned()
            .ok_or_else(|| format!("no such file: {}", path.display()))
    }
}

pub fn analyze_files(files: &[(&str, &str)]) -> SemaOutput {
    let mut map = HashMap::new();
    for (path, source) in files {
        map.insert(PathBuf::from(path), source.to_string());
    }
    let mut provider = MemoryProvider(map);
    analyze(Path::new(files[0].0), &mut provider)
}

pub fn analyze_one(source: &str) -> SemaOutput {
    analyze_files(&[("main.q", source)])
}

/// Analyzes, monomorphizes and lowers a single-file program, asserting that
/// every stage is clean except ownership (checked separately).
pub fn lower_to_mir(source: &str) -> MirProgram {
    let out = analyze_one(source);
    assert!(
        out.diagnostics.is_empty(),
        "compile errors: {:?}",
        out.diagnostics
    );
    let mono = monomorphize(&out.hir, MonoLimits::default());
    assert!(
        mono.diagnostics.is_empty(),
        "monomorphization errors: {:?}",
        mono.diagnostics
    );
    let lowered = lower(&mono.program);
    assert!(
        lowered.diagnostics.is_empty(),
        "lowering errors: {:?}",
        lowered.diagnostics
    );
    lowered.program
}

/// Like [`lower_to_mir`] but also requires the ownership analysis to be
/// clean. All tests using this double as ownership regressions.
pub fn compile_to_mir(source: &str) -> MirProgram {
    let program = lower_to_mir(source);
    let errors = check_ownership(&program);
    assert!(errors.is_empty(), "ownership errors: {errors:#?}");
    let errors = check_borrows(&program);
    assert!(errors.is_empty(), "borrow errors: {errors:#?}");
    program
}

/// Ownership diagnostics of a program (which may have none).
pub fn ownership_errors(source: &str) -> Vec<OwnershipError> {
    check_ownership(&lower_to_mir(source))
}

/// Borrow-checking diagnostics of a program (which may have none).
pub fn borrow_errors(source: &str) -> Vec<OwnershipError> {
    check_borrows(&lower_to_mir(source))
}
