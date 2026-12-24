# Getting started

This tutorial takes you from nothing to a running Quintry program. It only
uses commands that exist in this repository.

## 1. Install

Build the compiler from a checkout (a release archive contains the same
`quintry` binary):

```sh
cargo build --release -p qsc
# the binary is at target/<target>/release/quintry
install -m 755 target/x86_64-unknown-linux-musl/release/quintry ~/.local/bin/quintry
```

See [Install](../README.md#install) for the packaging scripts and the
Linux/Windows notes. Verify the binary:

```sh
quintry --version
quintry --help
```

## 2. Create a project

```sh
quintry new hello
cd hello
```

This creates:

```text
hello/
├── quintry.toml
└── src/
    └── main.q
```

> Quintry source files use the `.q` extension established by the module
> system. (The release task's `main.qn` example is illustrative.)

`quintry.toml` is the project manifest:

```toml
[project]
name = "hello"
version = "1.0.0"
entry = "src/main.q"
```

- `name` - the project name (also the directory name).
- `version` - informational; defaults to `1.0.0`.
- `entry` - the program's entry file, relative to the project root.

The manifest is a deliberately small TOML subset: only `[project]` and these
three keys are accepted; unknown keys are errors. `entry` must stay inside the
project (no absolute paths, no `..`).

## 3. The starter program

`src/main.q` contains:

```q
fn greet(name: Text) -> Text {
    "Hello, " + name + "!"
}

fn main() {
    println(greet("hello"));
}
```

Notes:

- `Text` is UTF-8 and immutable. It is not `Copy`: assignment and function
  arguments move it, `&Text` borrows it, and `+`, `==`, `print` read it.
- `println` writes a line. `print` writes without a newline.
- `main` may return `Unit`, `Int`, `Bool` or `Text`.

## 4. Check, build and run

```sh
quintry check hello          # from the parent directory
quintry run hello
quintry build hello
```

- `check` type-checks without executing. Add `--explain` for QRE explanations
  of theorem outcomes.
- `run` compiles and executes on the interpreter by default; add
  `--engine cranelift` for native JIT execution.
- `build` compiles to a **standalone executable** in the project's `build/`
  directory (`main` on Linux, `main.exe` on Windows). The final link is
  driven by `rustc`, so a Rust toolchain must be installed on the machine
  doing the build; the resulting executable itself is standalone.

All commands accept either the project directory, its `quintry.toml`, or a
single source file.

## 5. A slightly bigger program

```q
struct Counter {
    value: Int,
}

fn bump(counter: &mut Counter) {
    (*counter).value += 1;  // field access through a reference needs an explicit dereference
}

fn main() -> Int {
    let mut counter = Counter { value: 0 };
    for _step in 0..3 {
        bump(&mut counter);
    };
    println(counter.value);
    counter.value
}
```

```sh
quintry run program.q --engine cranelift
```

This exercises `for`, compound assignment, structs, mutable borrows and Text
printing of an integer.

## 6. Reading errors

```sh
$ quintry check bad.q
error[E0301]: cannot find `missing` in this scope at bad.q:1:13-1:20
```

Every diagnostic has:

- a stable code (`E0301`),
- a severity (`error`, `warning`),
- a message,
- a `file:line:column` location.

Theorem diagnostics can additionally be explained:

```sh
quintry check --explain theorems.q
```

QRE explanations copy the QPT status (`VERIFIED`, `INVALID`, `UNPROVEN`),
describe the failure and may offer a suggestion. Suggestions are **not**
verified fixes, and QRE never changes a status.

## 7. Where to go next

- [Grammar reference](GRAMMAR.md) - the language surface.
- [Design](DESIGN.md) - architecture and semantics.
- [QPT](QPT.md) - the trusted proof kernel and QRE.
- [Roadmap](ROADMAP.md) and [1.0 release plan](RELEASE_1_0.md) - what is
  planned and what is still missing.
