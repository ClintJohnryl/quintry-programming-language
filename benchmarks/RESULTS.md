# Benchmark results

Produced by `./benchmarks/run.sh` (best of 3 runs). Methodology and reporting
rules: [docs/RELEASE_1_0.md §6](../docs/RELEASE_1_0.md). Treat these as
indicative for one machine, not as general performance claims.

## Environment

- Date: 2026-12-23
- Machine: WSL2, Linux 6.6.87.2-microsoft-standard-WSL2 x86_64
- CPU: Intel Core i3-N300
- Quintry: 0.1.0 (uncommitted working tree on top of `6c1d1b2`)
- Rust: rustc 1.100.1
- Python: 3.13.12
- C comparator: not measured (no C toolchain on this machine)

## Runtime (lower is better)

| Workload | Quintry interpreter | Quintry Cranelift | rustc -O | Python 3 |
| --- | --- | --- | --- | --- |
| fib(20) | 36 ms | 12 ms | 9 ms | 29 ms |
| sum 5e4 | 68 ms | 6 ms | 5 ms | 32 ms |
| text x2000 | 19 ms | 13 ms | 5 ms | 24 ms |

Quintry's native engine includes JIT compilation in these numbers; the Rust
binaries were precompiled. The interpreter is the semantic reference and is
not expected to win.

## Compile time (1000 functions)

| Tool | Time |
| --- | --- |
| `quintry check` (front end only) | 25 ms |
| `quintry codegen` (front end + MIR + Cranelift machine code) | 247 ms |
| `rustc --emit=metadata` (front end only) | 240 ms |
| `rustc -O --emit=obj` (front end + LLVM codegen) | 265 ms |

Interpretation: the earlier "3-5x faster than rustc" observation mixed phases.
On this workload the **front end** is about 10x faster (25 ms vs 240 ms), while
**full codegen** is roughly comparable (247 ms vs 265 ms). Only the front-end
claim is supported; neither number should be advertised without reproducing
this script on the target machine.

## Notes and caveats

- The interpreter has a 1,000,000-step limit, which caps the size of
  interpreted benchmark workloads (fib(24) and a 1e6-element loop exceed it).
- `Text` concatenation in Quintry allocates in an arena; the Rust comparison
  also reallocates per concatenation, but the runtimes differ in allocation
  strategy.
- WSL2 scheduling adds noise; repeat on native hardware before quoting.
