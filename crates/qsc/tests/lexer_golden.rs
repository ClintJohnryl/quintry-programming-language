//! Golden tests for the lexer.
//!
//! Each `tests/golden/lexer/<name>.q` fixture is lexed and rendered; the
//! output must match `<name>.golden`. Re-bless after intentional changes:
//!
//! ```sh
//! QUINTRY_BLESS=1 cargo test --test lexer_golden
//! ```

use std::fs;
use std::path::{Path, PathBuf};

use qsc::diag::LineIndex;
use qsc::lexer::lex;

fn render(src: &str) -> String {
    let output = lex(src);
    let index = LineIndex::new(src);
    let mut out = String::new();

    out.push_str("== tokens ==\n");
    for token in &output.tokens {
        let text = &src[token.span.range()];
        out.push_str(&format!(
            "{} {:?} {}\n",
            token.kind.name(),
            text,
            index.render_span(src, token.span)
        ));
    }

    out.push_str("== diagnostics ==\n");
    for diag in &output.diagnostics {
        out.push_str(&format!(
            "{} {}: {} {}\n",
            diag.code,
            diag.severity.as_str(),
            diag.message,
            index.render_span(src, diag.span)
        ));
    }

    out
}

fn fixtures() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden/lexer");
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|err| panic!("cannot read {}: {err}", dir.display()))
        .map(|entry| entry.expect("dir entry").path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("q"))
        .collect();
    files.sort();
    files
}

#[test]
fn lexer_golden() {
    let bless = std::env::var_os("QUINTRY_BLESS").is_some();
    let files = fixtures();
    assert!(!files.is_empty(), "no lexer fixtures found");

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
