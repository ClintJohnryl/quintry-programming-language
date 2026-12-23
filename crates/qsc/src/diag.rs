//! Source locations and structured diagnostics.
//!
//! Diagnostics are data, not prose: the same [`Diag`] can be rendered for a
//! human or serialized for an AI consumer. `code` values are stable
//! identifiers (for example `E0101`) and must not be reused for new meanings.

use std::fmt;
use std::ops::Range;

/// A byte range into a UTF-8 source file.
///
/// Spans always fall on `char` boundaries of the source they came from.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        debug_assert!(start <= end);
        Span {
            start: start as u32,
            end: end as u32,
        }
    }

    pub fn range(self) -> Range<usize> {
        self.start as usize..self.end as usize
    }

    /// The smallest span covering both spans.
    pub fn join(self, other: Span) -> Span {
        Span {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }

    pub fn is_empty(self) -> bool {
        self.start == self.end
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    Error,
    Warning,
    Note,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Note => "note",
        }
    }
}

/// A structured compiler diagnostic.
#[derive(Clone, Debug)]
pub struct Diag {
    pub code: &'static str,
    pub severity: Severity,
    pub message: String,
    pub span: Span,
    pub notes: Vec<String>,
}

impl Diag {
    pub fn error(code: &'static str, span: Span, message: impl Into<String>) -> Self {
        Diag {
            code,
            severity: Severity::Error,
            message: message.into(),
            span,
            notes: Vec::new(),
        }
    }

    pub fn warning(code: &'static str, span: Span, message: impl Into<String>) -> Self {
        Diag {
            code,
            severity: Severity::Warning,
            message: message.into(),
            span,
            notes: Vec::new(),
        }
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }
}

impl fmt::Display for Diag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}[{}]: {}",
            self.severity.as_str(),
            self.code,
            self.message
        )
    }
}

/// Maps byte offsets to 1-based line/column pairs.
///
/// Lines are separated by `\n`. Columns count Unicode scalar values from the
/// start of the line (a tab is one column).
#[derive(Clone, Debug)]
pub struct LineIndex {
    /// Byte offset of the first character of each line.
    line_starts: Vec<u32>,
}

impl LineIndex {
    pub fn new(src: &str) -> Self {
        let mut line_starts = vec![0];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i as u32 + 1);
            }
        }
        LineIndex { line_starts }
    }

    /// 1-based `(line, column)` of a byte offset.
    pub fn line_col(&self, src: &str, offset: u32) -> (u32, u32) {
        let line = match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i - 1, // line_starts[0] == 0, so i >= 1
        };
        let line_start = self.line_starts[line] as usize;
        let col = src[line_start..offset as usize].chars().count();
        (line as u32 + 1, col as u32 + 1)
    }

    /// Human-readable `line:col-line:col` for a span.
    pub fn render_span(&self, src: &str, span: Span) -> String {
        let (start_line, start_col) = self.line_col(src, span.start);
        let (end_line, end_col) = self.line_col(src, span.end);
        format!("{start_line}:{start_col}-{end_line}:{end_col}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_col_ascii() {
        let src = "abc\ndef";
        let index = LineIndex::new(src);
        assert_eq!(index.line_col(src, 0), (1, 1));
        assert_eq!(index.line_col(src, 3), (1, 4));
        assert_eq!(index.line_col(src, 4), (2, 1));
        assert_eq!(index.line_col(src, 7), (2, 4));
    }

    #[test]
    fn line_col_unicode_counts_chars() {
        // "é" is 2 bytes but 1 character.
        let src = "éx\nü";
        let index = LineIndex::new(src);
        assert_eq!(index.line_col(src, 2), (1, 2));
        assert_eq!(index.line_col(src, 3), (1, 3));
        assert_eq!(index.line_col(src, 4), (2, 1));
        assert_eq!(index.line_col(src, 6), (2, 2));
    }

    #[test]
    fn line_col_trailing_newline() {
        let src = "a\n";
        let index = LineIndex::new(src);
        assert_eq!(index.line_col(src, 2), (2, 1));
    }

    #[test]
    fn render_span_is_one_based() {
        let src = "let x";
        let index = LineIndex::new(src);
        assert_eq!(index.render_span(src, Span::new(4, 5)), "1:5-1:6");
    }

    #[test]
    fn span_join() {
        let a = Span::new(2, 4);
        let b = Span::new(10, 12);
        assert_eq!(a.join(b), Span::new(2, 12));
        assert_eq!(a.join(Span::new(3, 5)), Span::new(2, 5));
    }
}
