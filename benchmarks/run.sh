#!/usr/bin/env bash
# Reproducible micro-benchmarks for Quintry.
#
# Methodology and reporting rules: docs/RELEASE_1_0.md §6.
# Every measurement is repeated; the best wall-clock time is reported along
# with the environment so a number is never quoted without its context.
#
#   ./benchmarks/run.sh          # default: 3 runs per measurement
#   RUNS=5 ./benchmarks/run.sh   # more repetitions
#
# C is not measured on machines without a C toolchain (this one has none);
# the script says so instead of silently skipping it.
set -euo pipefail
cd "$(dirname "$0")/.."

RUNS="${RUNS:-3}"
TARGET="${TARGET:-x86_64-unknown-linux-musl}"
QUINTRY="target/$TARGET/release/quintry"

cargo build --release -p qsc >/dev/null

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

now_ms() { echo $(( $(date +%s%N) / 1000000 )); }

bench() { # label command...
    local label="$1"; shift
    local best="" start end ms
    for _ in $(seq "$RUNS"); do
        start=$(now_ms)
        if ! "$@" >/dev/null 2>&1; then
            printf '| %s | failed |\n' "$label"
            return 0
        fi
        end=$(now_ms)
        ms=$(( end - start ))
        if [ -z "$best" ] || [ "$ms" -lt "$best" ]; then best=$ms; fi
    done
    printf '| %s | %s ms |\n' "$label" "$best"
}

version="$(sed -n 's/^version = "\(.*\)"/\1/p' crates/qsc/Cargo.toml | head -n1)"
commit="$(git rev-parse --short HEAD 2>/dev/null || echo untracked)"
cpu="$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ *//')"

cat <<EOF
# Quintry benchmarks

- Date: $(date -u +%Y-%m-%dT%H:%MZ)
- Machine: $(uname -srm)
- CPU: ${cpu:-unknown}
- Quintry: $version ($commit)
- Rust: $(rustc --version)
- Python: $(python3 --version 2>&1)
- Runs per measurement: $RUNS (best of)

EOF

# --- workloads -------------------------------------------------------------
cat > "$WORK/fib.q" <<'EOF'
fn fib(n: Int) -> Int {
    if n < 2 { n } else { fib(n - 1) + fib(n - 2) }
}
fn main() -> Int { fib(20) }
EOF
cat > "$WORK/fib.rs" <<'EOF'
fn fib(n: i64) -> i64 { if n < 2 { n } else { fib(n - 1) + fib(n - 2) } }
fn main() { println!("{}", fib(20)); }
EOF
cat > "$WORK/fib.py" <<'EOF'
def fib(n):
    return n if n < 2 else fib(n - 1) + fib(n - 2)
print(fib(20))
EOF

cat > "$WORK/sum.q" <<'EOF'
fn main() -> Int {
    let mut i = 0;
    let mut sum = 0;
    while i < 50000 {
        sum += i;
        i += 1;
    };
    sum
}
EOF
cat > "$WORK/sum.rs" <<'EOF'
fn main() {
    let mut i: i64 = 0;
    let mut sum: i64 = 0;
    while i < 50_000 { sum += i; i += 1; }
    println!("{sum}");
}
EOF
cat > "$WORK/sum.py" <<'EOF'
i = 0
total = 0
while i < 50_000:
    total += i
    i += 1
print(total)
EOF

cat > "$WORK/text.q" <<'EOF'
fn main() -> Text {
    let mut text = "";
    let mut i = 0;
    while i < 2000 {
        text = text + "x";
        i += 1;
    };
    text
}
EOF
cat > "$WORK/text.rs" <<'EOF'
fn main() {
    let mut text = String::new();
    for _ in 0..2000 { text = text + "x"; }
    println!("{}", text.len());
}
EOF
cat > "$WORK/text.py" <<'EOF'
text = ""
for _ in range(2000):
    text = text + "x"
print(len(text))
EOF

# Compile-scaling workload: 1000 small functions plus a caller.
{
    for i in $(seq 0 999); do echo "fn f$i(x: Int) -> Int { x + $i }"; done
    echo -n "fn main() -> Int { "
    for i in $(seq 0 100 900); do echo -n "f$i($i) + "; done
    echo "0 }"
} > "$WORK/big.q"
{
    for i in $(seq 0 999); do echo "fn f$i(x: i64) -> i64 { x + $i }"; done
    echo -n "fn entry() -> i64 { "
    for i in $(seq 0 100 900); do echo -n "f$i($i) + "; done
    echo "0 }"
    echo "fn main() { let _ = entry(); }"
} > "$WORK/big.rs"

rustc -O -o "$WORK/fib_rs" "$WORK/fib.rs"
rustc -O -o "$WORK/sum_rs" "$WORK/sum.rs"
rustc -O -o "$WORK/text_rs" "$WORK/text.rs"

echo "## Runtime"
echo
echo "| Workload | Tool | Time |"
echo "| --- | --- | --- |"
bench "fib(20) | quintry interpreter" "$QUINTRY" run "$WORK/fib.q"
bench "fib(20) | quintry cranelift" "$QUINTRY" run --engine cranelift "$WORK/fib.q"
bench "fib(20) | rustc -O" "$WORK/fib_rs"
bench "fib(20) | python3" python3 "$WORK/fib.py"
bench "sum 5e4 | quintry interpreter" "$QUINTRY" run "$WORK/sum.q"
bench "sum 5e4 | quintry cranelift" "$QUINTRY" run --engine cranelift "$WORK/sum.q"
bench "sum 5e4 | rustc -O" "$WORK/sum_rs"
bench "sum 5e4 | python3" python3 "$WORK/sum.py"
bench "text x2000 | quintry interpreter" "$QUINTRY" run "$WORK/text.q"
bench "text x2000 | quintry cranelift" "$QUINTRY" run --engine cranelift "$WORK/text.q"
bench "text x2000 | rustc -O" "$WORK/text_rs"
bench "text x2000 | python3" python3 "$WORK/text.py"

echo
echo "## Compile time (1000 functions, front end + codegen)"
echo
echo "| Workload | Tool | Time |"
echo "| --- | --- | --- |"
bench "big.q | quintry check" "$QUINTRY" check "$WORK/big.q"
bench "big.q | quintry codegen" "$QUINTRY" codegen "$WORK/big.q"
bench "big.rs | rustc --emit=metadata" rustc --emit=metadata --out-dir "$WORK" "$WORK/big.rs"
bench "big.rs | rustc -O --emit=obj" rustc -O --emit=obj --out-dir "$WORK" "$WORK/big.rs"

echo
if command -v cc >/dev/null 2>&1; then
    echo "(C comparator: add cc workloads here.)"
else
    echo "**C comparator not measured:** no C toolchain on this machine."
fi
