//! `qsc` - the Quintry compiler.
//!
//! The crate is deliberately one crate for now: module boundaries are cheap,
//! premature crate splits are not. The trusted proof kernel (`qpt`) becomes an
//! independent crate when its implementation begins.

#![forbid(unsafe_code)]

pub mod ast;
pub mod diag;
pub mod hir;
pub mod lexer;
pub mod mir;
pub mod parser;
pub mod sema;

#[cfg(test)]
mod test_support;
