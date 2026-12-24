//! Runtime support for natively compiled Quintry programs.
//!
//! Generated code calls these functions through the C ABI. Error state is
//! thread-local, and the JIT executes on the calling thread, so the driver can
//! inspect it after execution.
//!
//! # Native `Text`
//!
//! A `Text` value is a pointer to an immutable, 8-byte-aligned buffer:
//!
//! ```text
//! offset 0:  u64 little-endian payload length
//! offset 8:  payload bytes (UTF-8)
//! ```
//!
//! Literals live in the JIT module's data section for the lifetime of the
//! compiled program. Dynamically created values (currently `Text + Text`) are
//! owned by a thread-local arena: nothing frees an individual value, and the
//! arena is cleared before the next run. This makes double frees impossible and
//! keeps the peak bounded by the allocations of one run; it is a documented
//! trade-off until the language has destructors/drop elaboration.
//!
//! Reading a buffer requires `unsafe`: the pointer comes from JIT code. The
//! invariant is that every pointer passed here was produced by this compiler
//! (a data-section literal or an arena allocation) and stays valid for the
//! duration of the call.

#![deny(unsafe_code)]

use std::cell::RefCell;
use std::io::Write;

/// Error codes shared with generated code.
pub const ERROR_DIVISION_BY_ZERO: i32 = 1;
pub const ERROR_OVERFLOW: i32 = 2;
pub const ERROR_INVALID_INSTRUCTION: i32 = 3;
pub const ERROR_INPUT: i32 = 4;

/// Size of the length header preceding every `Text` payload.
pub const TEXT_HEADER_SIZE: usize = 8;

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
    /// Owns every dynamically created `Text` value of the current run.
    static TEXT_ARENA: RefCell<Vec<Box<[u8]>>> = const { RefCell::new(Vec::new()) };
}

/// Records a runtime error raised by generated code. The first error wins.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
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
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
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

/// Releases the `Text` values of the previous run.
pub fn clear_text_arena() {
    TEXT_ARENA.with(|arena| arena.borrow_mut().clear());
}

/// Writes an integer to standard output (`print`/`println`).
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn quintry_rt_print_int(value: i64, newline: i64) {
    if newline != 0 {
        println!("{value}");
    } else {
        print!("{value}");
    }
}

/// Writes a boolean to standard output (`print`/`println`).
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn quintry_rt_print_bool(value: i64, newline: i64) {
    if newline != 0 {
        println!("{}", value != 0);
    } else {
        print!("{}", value != 0);
    }
}

/// Writes a `Text` value to standard output.
///
/// # Safety
///
/// `text` must point to a live Text buffer (see the module documentation).
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn quintry_rt_print_text(text: *const u8, newline: i64) {
    // SAFETY: generated code passes a live Text buffer (see the module docs).
    let bytes = unsafe { text_slice(text) };
    let mut out = std::io::stdout().lock();
    let _ = out.write_all(bytes);
    if newline != 0 {
        let _ = out.write_all(b"\n");
    }
    let _ = out.flush();
}

/// Content equality of two `Text` values (1 when equal, 0 otherwise).
///
/// # Safety
///
/// `left` and `right` must point to live Text buffers.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn quintry_rt_text_eq(left: *const u8, right: *const u8) -> i64 {
    // SAFETY: both pointers are live Text buffers (see the module docs).
    let (left, right) = unsafe { (text_slice(left), text_slice(right)) };
    i64::from(left == right)
}

/// Copies `bytes` into a new arena-owned Text buffer.
fn text_from_bytes(bytes: &[u8]) -> *const u8 {
    let mut buffer = Vec::with_capacity(TEXT_HEADER_SIZE + bytes.len());
    buffer.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    buffer.extend_from_slice(bytes);
    let buffer = buffer.into_boxed_slice();
    let pointer = buffer.as_ptr();
    TEXT_ARENA.with(|arena| arena.borrow_mut().push(buffer));
    pointer
}

/// Concatenates two `Text` values into a new arena-owned buffer.
///
/// # Safety
///
/// `left` and `right` must point to live Text buffers.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn quintry_rt_text_concat(left: *const u8, right: *const u8) -> *const u8 {
    // SAFETY: both pointers are live Text buffers (see the module docs).
    let (left, right) = unsafe { (text_slice(left), text_slice(right)) };
    let mut bytes = Vec::with_capacity(left.len() + right.len());
    bytes.extend_from_slice(left);
    bytes.extend_from_slice(right);
    text_from_bytes(&bytes)
}

/// Reads one line from standard input (without its line ending).
///
/// EOF yields empty text. A read error is recorded through the runtime error
/// channel and yields empty text; generated code checks for the error.
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn quintry_rt_input_text() -> *const u8 {
    use std::io::BufRead;
    let mut line = String::new();
    match std::io::stdin().lock().read_line(&mut line) {
        Ok(_) => {
            while line.ends_with('\n') || line.ends_with('\r') {
                line.pop();
            }
            text_from_bytes(line.as_bytes())
        }
        Err(_) => {
            quintry_rt_error(i64::from(ERROR_INPUT), 0, 0, 0);
            text_from_bytes(b"")
        }
    }
}

/// Renders an integer as `Text` (arena-owned).
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn quintry_rt_int_to_text(value: i64) -> *const u8 {
    text_from_bytes(value.to_string().as_bytes())
}

/// Renders a boolean as `Text` (arena-owned).
#[allow(unsafe_code)]
#[unsafe(no_mangle)]
pub extern "C" fn quintry_rt_bool_to_text(value: i64) -> *const u8 {
    text_from_bytes(if value != 0 { b"true" } else { b"false" })
}

/// Reads a `Text` buffer.
///
/// # Safety
///
/// `text` must point to a live buffer laid out as documented in the module
/// header (header + at least `len` UTF-8 bytes).
#[allow(unsafe_code)]
unsafe fn text_slice<'a>(text: *const u8) -> &'a [u8] {
    // SAFETY: guaranteed by the caller.
    unsafe {
        let len = std::ptr::read(text as *const u64) as usize;
        std::slice::from_raw_parts(text.add(TEXT_HEADER_SIZE), len)
    }
}

/// Converts a `Text` returned by JIT code into an owned Rust string.
///
/// # Safety
///
/// `text` must point to a live Text buffer (see [`text_slice`]).
#[allow(unsafe_code)]
pub unsafe fn text_to_string(text: *const u8) -> String {
    // SAFETY: guaranteed by the caller.
    let bytes = unsafe { text_slice(text) };
    String::from_utf8_lossy(bytes).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A Text buffer laid out like compiled literals.
    fn buffer(bytes: &[u8]) -> Box<[u8]> {
        let mut buffer = Vec::with_capacity(TEXT_HEADER_SIZE + bytes.len());
        buffer.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        buffer.extend_from_slice(bytes);
        buffer.into_boxed_slice()
    }

    #[test]
    #[allow(unsafe_code)]
    fn text_concat_allocates_in_the_arena_and_compares_contents() {
        let left = buffer("hé".as_bytes());
        let right = buffer("llo".as_bytes());
        // SAFETY: both buffers are live for the duration of the calls.
        unsafe {
            let joined = quintry_rt_text_concat(left.as_ptr(), right.as_ptr());
            // The arena keeps the result alive after the call.
            assert_eq!(text_slice(joined), "héllo".as_bytes());
            assert_eq!(quintry_rt_text_eq(joined, joined), 1);
            assert_eq!(quintry_rt_text_eq(left.as_ptr(), right.as_ptr()), 0);
            assert_eq!(quintry_rt_text_eq(left.as_ptr(), left.as_ptr()), 1);
        }
        clear_text_arena();
    }

    #[test]
    #[allow(unsafe_code)]
    fn text_lengths_are_not_terminator_based() {
        // An embedded NUL must not truncate the payload.
        let embedded = buffer(b"a\0b");
        // SAFETY: the buffer is live for the duration of the call.
        unsafe {
            assert_eq!(text_slice(embedded.as_ptr()), b"a\0b");
        }
    }
}
