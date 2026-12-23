//! Runtime support for natively compiled Quintry programs.
//!
//! Generated code calls these functions through the C ABI. Error state is
//! thread-local, and the JIT executes on the calling thread, so the driver can
//! inspect it after execution.
//!
//! This module contains no `unsafe` code.

use std::cell::RefCell;

/// Error codes shared with generated code.
pub const ERROR_DIVISION_BY_ZERO: i32 = 1;
pub const ERROR_OVERFLOW: i32 = 2;
pub const ERROR_INVALID_INSTRUCTION: i32 = 3;

/// A runtime error raised by native code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeError {
    pub code: i32,
    pub function: u32,
    pub span_start: u32,
    pub span_end: u32,
}

thread_local! {
    static LAST_ERROR: RefCell<Option<NativeError>> = const { RefCell::new(None) };
}

/// Records a runtime error raised by generated code. The first error wins.
pub extern "C" fn quintry_rt_error(code: i64, function: i64, span_start: i64, span_end: i64) {
    LAST_ERROR.with(|slot| {
        let mut slot = slot.borrow_mut();
        if slot.is_none() {
            *slot = Some(NativeError {
                code: code as i32,
                function: function as u32,
                span_start: span_start as u32,
                span_end: span_end as u32,
            });
        }
    });
}

/// Returns non-zero when an error has been recorded. Generated code checks
/// this after every call to propagate errors up the stack.
pub extern "C" fn quintry_rt_pending_error() -> i64 {
    LAST_ERROR.with(|slot| i64::from(slot.borrow().is_some()))
}

/// Takes the recorded error, if any.
pub fn take_error() -> Option<NativeError> {
    LAST_ERROR.with(|slot| slot.borrow_mut().take())
}

/// Clears any recorded error.
pub fn clear_error() {
    LAST_ERROR.with(|slot| *slot.borrow_mut() = None);
}
