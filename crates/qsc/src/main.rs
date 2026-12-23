#![forbid(unsafe_code)]

//! `quintry` - command-line driver for the Quintry compiler.
//!
//! Commands:
//!   quintry lex <file>     print the token stream of a file
//!   quintry parse <file>   print the AST and diagnostics of a file
//!   quintry check <file>   run semantic analysis and print diagnostics
//!   quintry hir <file>     print the typed HIR and diagnostics (development)

use std::io::Write;
use std::path::Path;
use std::process::ExitCode;

use qsc::ast::sexpr;
use qsc::diag::{Diag, LineIndex, Severity};
use qsc::lexer::lex;
use qsc::parser::parse;
use qsc::sema::{SourceProvider, analyze};

const USAGE: &str = "usage: quintry <lex|parse|check|hir> <file>";

/// Reads module files from the filesystem.
struct FsProvider;

impl SourceProvider for FsProvider {
    fn read(&mut self, path: &Path) -> Result<String, String> {
        std::fs::read_to_string(path).map_err(|err| err.to_string())
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, file] if cmd.as_str() == "lex" => lex_file(file),
        [cmd, file] if cmd.as_str() == "parse" => parse_file(file),
        [cmd, file] if cmd.as_str() == "check" => analyze_file(file, false),
        [cmd, file] if cmd.as_str() == "hir" => analyze_file(file, true),
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn read_source(path: &str) -> Option<String> {
    match std::fs::read_to_string(path) {
        Ok(src) => Some(src),
        Err(err) => {
            eprintln!("error: cannot read `{path}`: {err}");
            None
        }
    }
}

/// Writes to stdout; returns an exit code if the caller should stop.
fn print_stdout(text: &str) -> Option<ExitCode> {
    let mut stdout = std::io::stdout().lock();
    match stdout.write_all(text.as_bytes()) {
        Ok(()) => None,
        // A closed pipe (e.g. `quintry lex f.q | head`) is not an error.
        Err(err) if err.kind() == std::io::ErrorKind::BrokenPipe => Some(ExitCode::SUCCESS),
        Err(err) => {
            eprintln!("error: cannot write output: {err}");
            Some(ExitCode::from(2))
        }
    }
}

fn report_diagnostics<'a>(src: &str, diagnostics: impl IntoIterator<Item = &'a Diag>) -> bool {
    let index = LineIndex::new(src);
    let mut failed = false;
    for diag in diagnostics {
        failed |= diag.severity == Severity::Error;
        eprintln!(
            "{}[{}]: {} at {}",
            diag.severity.as_str(),
            diag.code,
            diag.message,
            index.render_span(src, diag.span)
        );
        for note in &diag.notes {
            eprintln!("  note: {note}");
        }
    }
    failed
}

fn lex_file(path: &str) -> ExitCode {
    let Some(src) = read_source(path) else {
        return ExitCode::from(2);
    };
    let index = LineIndex::new(&src);
    let output = lex(&src);

    let mut rendered = String::new();
    for token in &output.tokens {
        let text = &src[token.span.range()];
        rendered.push_str(&format!(
            "{:<12} {:?} @ {}\n",
            token.kind.name(),
            text,
            index.render_span(&src, token.span)
        ));
    }
    if let Some(code) = print_stdout(&rendered) {
        return code;
    }

    if report_diagnostics(&src, &output.diagnostics) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn parse_file(path: &str) -> ExitCode {
    let Some(src) = read_source(path) else {
        return ExitCode::from(2);
    };
    let lexed = lex(&src);
    let parsed = parse(&src, &lexed.tokens);

    let mut rendered = sexpr(&parsed.program, &src);
    rendered.push('\n');
    if let Some(code) = print_stdout(&rendered) {
        return code;
    }

    let diagnostics = lexed.diagnostics.iter().chain(parsed.diagnostics.iter());
    if report_diagnostics(&src, diagnostics) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn analyze_file(path: &str, show_hir: bool) -> ExitCode {
    let mut provider = FsProvider;
    let output = analyze(Path::new(path), &mut provider);

    if show_hir {
        let mut rendered = output.hir.sexpr(&output.sources);
        rendered.push('\n');
        if let Some(code) = print_stdout(&rendered) {
            return code;
        }
    }

    let mut failed = false;
    for diagnostic in &output.diagnostics {
        failed |= diagnostic.diag.severity == Severity::Error;
        let module = diagnostic.module.0 as usize;
        let source = &output.sources[module];
        let index = LineIndex::new(source);
        let file = &output.hir.modules[module].path;
        eprintln!(
            "{}[{}]: {} at {}:{}",
            diagnostic.diag.severity.as_str(),
            diagnostic.diag.code,
            diagnostic.diag.message,
            file,
            index.render_span(source, diagnostic.diag.span)
        );
        for note in &diagnostic.diag.notes {
            eprintln!("  note: {note}");
        }
    }

    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
