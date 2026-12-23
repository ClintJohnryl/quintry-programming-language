//! Helpers shared by unit tests.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use crate::mir::MirProgram;
use crate::mir::lower::lower;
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

/// Analyzes and lowers a single-file program, asserting that both stages are
/// clean.
pub fn compile_to_mir(source: &str) -> MirProgram {
    let out = analyze_one(source);
    assert!(
        out.diagnostics.is_empty(),
        "compile errors: {:?}",
        out.diagnostics
    );
    let lowered = lower(&out.hir);
    assert!(
        lowered.diagnostics.is_empty(),
        "lowering errors: {:?}",
        lowered.diagnostics
    );
    lowered.program
}
