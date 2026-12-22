#![forbid(unsafe_code)]

//! `quintry` - command-line driver for the Quintry compiler.
//!
//! Current commands:
//!   quintry lex <file>   print the token stream and diagnostics of a file

use std::io::Write;
use std::process::ExitCode;

use qsc::diag::{LineIndex, Severity};
use qsc::lexer::lex;

const USAGE: &str = "usage: quintry lex <file>";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, file] if cmd.as_str() == "lex" => lex_file(file),
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn lex_file(path: &str) -> ExitCode {
    let src = match std::fs::read_to_string(path) {
        Ok(src) => src,
        Err(err) => {
            eprintln!("error: cannot read `{path}`: {err}");
            return ExitCode::from(2);
        }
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

    // A closed pipe (e.g. `quintry lex f.q | head`) is not an error.
    let mut stdout = std::io::stdout().lock();
    if let Err(err) = stdout.write_all(rendered.as_bytes()) {
        if err.kind() != std::io::ErrorKind::BrokenPipe {
            eprintln!("error: cannot write output: {err}");
            return ExitCode::from(2);
        }
        return ExitCode::SUCCESS;
    }

    let mut failed = false;
    for diag in &output.diagnostics {
        failed |= diag.severity == Severity::Error;
        eprintln!(
            "{}[{}]: {} at {}",
            diag.severity.as_str(),
            diag.code,
            diag.message,
            index.render_span(&src, diag.span)
        );
    }

    if failed {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
