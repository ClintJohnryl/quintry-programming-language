# Quintry Native Representation (M6.5)

**Status:** initial native representation, implemented by the Cranelift backend.
**Scope:** natively executed programs (monomorphized, validated MIR) on 64-bit targets.

The interpreter is the semantic reference and is unaffected by this document:
it executes structured `Value`s, not memory layout. This document defines only
how the native backend lays values out in memory and passes them between
functions.

## 1. Scalars

| Quintry type | Machine representation | Size | Align |
| --- | --- | --- | --- |
| `Int` | `i64` | 8 | 8 |
| `Bool` | `i8` (0 or 1) | 1 | 1 |
| `Unit`, `Never` | no machine value | 0 | 1 |
| `fn(...) -> ...` | function pointer | 8 | 8 |
| `&T`, `&mut T` | pointer (see below) | 8 | 8 |

`Text` has **no** native representation yet; it is rejected with a structured
error (a string runtime needs a memory-management design first).

### References (M8.4)

- **Native:** a reference is the address of the referenced place, a
  pointer-sized scalar passed in registers. Mutability is static: shared and
  mutable references share one runtime representation, and the type system
  keeps them distinct. Aggregate fields holding references follow normal field
  layout. Borrowed scalar locals are spilled to stack slots (they need an
  address); aggregates are already in memory.
- **Interpreter:** a reference is a safe storage locator (frame id, local,
  projection), resolved with bounds and variant checks. Stale targets are
  controlled runtime errors, never memory errors.
- **Validity:** the borrow checker guarantees that target storage outlives the
  reference. Since M8.5 the language has `*place` dereference and `&*r` /
  `&mut *r` reborrows; the interpreter resolves them through the checked
  locator, and the native backend loads the pointer and applies field offsets.
- **Destruction:** references own nothing, so no drop glue is required.

## 2. Structs and tuples

Layout is declaration order with natural alignment:

```text
offset = 0
for field in fields:
    offset = align_up(offset, align(field))
    field_offset = offset
    offset = offset + size(field)
size  = align_up(offset, align)
align = max(align(field), 1)
```

- Empty structs are zero-sized (alignment 1).
- No field reordering, no packing.
- Nested aggregates are laid out recursively.
- Recursive types (infinite size) are rejected.

Example: `struct S { a: Bool, b: Int, c: Bool }`

```text
a: offset 0,  size 1
b: offset 8,  size 8   (7 bytes padding)
c: offset 16, size 1
size 24, align 8      (7 bytes trailing padding)
```

## 3. Enums

```text
discriminant: u32 at offset 0 (size 4, align 4), variant declaration index
payload_offset = align_up(4, max variant payload align)
payload_size   = max variant payload size
align          = max(4, payload align)
size           = align_up(payload_offset + payload_size, align)
```

- Each variant's payload is laid out like a struct of its field types.
- Unit variants have an empty payload.
- Empty enums have size 4 and no constructible values.
- No niche optimization; the discriminant is always present.

Example: `enum E { A, B(Int) }`

```text
discriminant: offset 0
payload:      offset 8 (align 8), size 8
size 16, align 8
```

`enum E2 { A(Bool), B(Int) }`: payload align 8, payload offset 8, size 16.

## 4. Memory and values

- **Scalar locals** live in Cranelift SSA variables (registers).
- **Aggregate locals** live in stack slots, except:
  - aggregate parameters, which are pointers to caller memory, and
  - the return place of an aggregate-returning function, which is the hidden
    return pointer (`sret`).
- Aggregates are never loaded wholesale: places project to addresses, and
  copies are recursive field-wise copies (padding bytes may be copied but are
  never interpreted).
- A `Downcast` does not change the address. Payload fields are at
  `payload_offset + variant field offset`. Every downcast re-checks the
  discriminant and traps with a runtime error on mismatch.
- Field access respects the computed offsets; loads/stores are emitted as
  unaligned-safe memory accesses (offsets are in fact aligned).

## 5. Internal calling convention (not a stable external ABI)

- Scalars are passed directly in registers (SystemV on x86-64).
- `Unit`/`Never` occupy no machine slot.
- Aggregate parameters are passed **by pointer** to caller-owned memory. The
  callee treats parameter memory as read-only (the language has no assignment).
- Aggregate returns use a hidden **sret** pointer as the first parameter; the
  function then returns nothing.
- Mixed scalar/aggregate parameters are supported in declaration order.
- Function values use the same convention.
- There is no C ABI compatibility guarantee.

## 6. Value semantics

- `Copy` and `Move` are not yet distinguished at runtime: both are reads.
  Ownership and drops are a later milestone.
- Aggregate construction writes fields into the destination; extraction reads
  fields.
- Assignment (M7) writes through places: scalar stores for scalar places and
  field-wise copies for aggregate places. The previous value is overwritten
  without drop glue.
- Arguments are passed indirectly without copying into the callee.
- There are no destructors or drop glue.
- Padding and inactive enum payload bytes may contain uninitialized data; they
  are never exposed as values. Reads of uninitialized locals are only possible
  in unreachable MIR blocks (validated MIR cannot reach them).

## 7. Unsupported cases

- `Text` (and any future heap-backed type)
- Recursive types with infinite size
- Aggregates larger than `i32::MAX` bytes
- External C ABI interoperability
- Drop/ownership semantics (no observable difference yet)
