//! Golden tests for MIR lowering.
//!
//! Each `tests/golden/mir/<name>.q` fixture is analyzed and lowered; the MIR
//! text plus all diagnostics must match `<name>.golden`.
//!
//! ```sh
//! QUINTRY_BLESS=1 cargo test --test mir_golden
//! ```

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};

use qsc::diag::LineIndex;
use qsc::mir::lower::lower;
use qsc::sema::{SourceProvider, analyze};

struct MemoryProvider(HashMap<PathBuf, String>);

impl SourceProvider for MemoryProvider {
    fn read(&mut self, path: &Path) -> Result<String, String> {
        self.0
            .get(path)
            .cloned()
            .ok_or_else(|| format!("no such file: {}", path.display()))
    }
}

fn render(src: &str) -> String {
    let mut files = HashMap::new();
    files.insert(PathBuf::from("main.q"), src.to_string());
    let mut provider = MemoryProvider(files);
    let out = analyze(Path::new("main.q"), &mut provider);
    let lowered = lower(&out.hir);

    let mut text = String::new();
    text.push_str("== mir ==\n");
    text.push_str(&lowered.program.text());
    text.push_str("== diagnostics ==\n");
    for diagnostic in out.diagnostics.iter().chain(lowered.diagnostics.iter()) {
        let module = diagnostic.module.0 as usize;
        let source = &out.sources[module];
        let index = LineIndex::new(source);
        let path = &out.hir.modules[module].path;
        text.push_str(&format!(
            "{} {}: {} at {}:{}\n",
            diagnostic.diag.code,
            diagnostic.diag.severity.as_str(),
            diagnostic.diag.message,
            path,
            index.render_span(source, diagnostic.diag.span)
        ));
        for note in &diagnostic.diag.notes {
            text.push_str(&format!("  note: {note}\n"));
        }
    }
    text
}

fn fixtures() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden/mir");
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|err| panic!("cannot read {}: {err}", dir.display()))
        .map(|entry| entry.expect("dir entry").path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("q"))
        .collect();
    files.sort();
    files
}

#[test]
fn mir_golden() {
    let bless = std::env::var_os("QUINTRY_BLESS").is_some();
    let files = fixtures();
    assert!(!files.is_empty(), "no MIR fixtures found");

    for path in files {
        let src = fs::read_to_string(&path).unwrap();
        let actual = render(&src);
        let golden = path.with_extension("golden");
        if bless {
            fs::write(&golden, &actual).unwrap();
        } else {
            let expected = fs::read_to_string(&golden)
                .map(|text| text.replace("\r\n", "\n"))
                .unwrap_or_else(|_| {
                    panic!(
                        "missing {}; run QUINTRY_BLESS=1 cargo test",
                        golden.display()
                    )
                });
            assert_eq!(
                actual,
                expected,
                "golden mismatch for {} (re-bless with QUINTRY_BLESS=1)",
                path.display()
            );
        }
    }
}
