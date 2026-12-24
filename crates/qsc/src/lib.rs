//! `qsc` - the Quintry compiler.
//!
//! The crate is deliberately one crate for now: module boundaries are cheap,
//! premature crate splits are not. The trusted proof kernel (`qpt`) becomes an
//! independent crate when its implementation begins.

// Allow-list, not a blanket policy: `codegen::cranelift`'s trampoline is the
// only module allowed to use `unsafe` (calling JIT-generated code has no safe
// Rust API). Everything else is checked by `deny`.
#![deny(unsafe_code)]

pub mod ast;
pub mod codegen;
pub mod diag;
pub mod hir;
pub mod lexer;
pub mod mir;
pub mod parser;
pub mod project;
pub mod qre;
pub mod sema;

#[cfg(test)]
mod test_support;
