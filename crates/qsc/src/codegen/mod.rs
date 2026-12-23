//! Native code generation.
//!
//! The Cranelift backend consumes only validated MIR; the MIR interpreter
//! remains the semantic reference.

pub mod cranelift;
pub mod runtime;

use crate::diag::Span;

/// A code-generation failure tied to a source location when possible.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodegenError {
    /// Source file the span refers to, when known.
    pub file: Option<String>,
    pub span: Option<Span>,
    pub message: String,
}

impl CodegenError {
    pub fn new(span: Option<Span>, message: impl Into<String>) -> Self {
        CodegenError {
            file: None,
            span,
            message: message.into(),
        }
    }

    pub fn unsupported(span: Span, message: impl Into<String>) -> Self {
        CodegenError::new(Some(span), message)
    }

    pub fn with_file(mut self, file: &str) -> Self {
        self.file = Some(file.to_string());
        self
    }
}
