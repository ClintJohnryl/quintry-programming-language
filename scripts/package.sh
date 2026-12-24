#!/usr/bin/env bash
# Builds the `quintry` compiler and packs it into downloadable archives.
#
#   ./scripts/package.sh [target]
#
# The target defaults to the one configured for this machine (see
# .cargo/config.toml). On this Linux host that is x86_64-unknown-linux-musl:
# a static binary that runs on any x86_64 Linux without a C toolchain.
# Run it on Windows/macOS (or pass their target with the matching toolchain)
# to produce quintry.exe / a Mach-O binary.
set -euo pipefail
cd "$(dirname "$0")/.."

target="${1:-$(awk -F'"' '/^target = / { print $2 }' .cargo/config.toml 2>/dev/null || true)}"
if [ -z "${target:-}" ]; then
    target="$(rustc -vV | awk '/^host:/ { print $2 }')"
fi

version="$(sed -n 's/^version = "\(.*\)"/\1/p' crates/qsc/Cargo.toml | head -n1)"

echo "building quintry $version for $target"
cargo build --release -p qsc --target "$target"
# The runtime archive is linked into standalone executables by `quintry build`.
cargo build --release -p quintry-rt --target "$target"

exe=""
case "$target" in
    *windows*) exe=".exe" ;;
esac
binary="target/$target/release/quintry$exe"
if [ ! -f "$binary" ]; then
    echo "error: expected binary at $binary" >&2
    exit 1
fi

# Display name drops the redundant "-unknown-" target component
# (x86_64-unknown-linux-musl -> x86_64-linux-musl); the compiler maps it back.
display="${target/-unknown-/-}"
name="quintry-$version-$display"
out="dist/$name"
rm -rf "$out"
mkdir -p "$out"
cp "$binary" "$out/"
cp "target/$target/release/libquintry_rt.a" "$out/"
cp README.md CHANGELOG.md "$out/"
# Dependency attribution (name, version, SPDX license expression) from Cargo
# metadata; full texts ship with each crate's source at crates.io.
cargo metadata --format-version 1 2>/dev/null | python3 -c "
import json, sys
meta = json.load(sys.stdin)
lines = ['Third-party dependencies of Quintry 1.0 (name version license):', '']
for pkg in sorted(meta['packages'], key=lambda p: p['name']):
    if pkg['name'] in ('qsc', 'qpt', 'quintry-rt'):
        continue
    lines.append(f\"{pkg['name']} {pkg['version']} {pkg.get('license') or '(see crate)'}\")
open('dist/THIRD_PARTY_LICENSES.txt', 'w').write(chr(10).join(lines) + chr(10))
" && cp dist/THIRD_PARTY_LICENSES.txt "$out/"
mkdir -p "$out/docs" "$out/examples"
cp docs/GETTING_STARTED.md docs/GRAMMAR.md "$out/docs/"
cp examples/*.q "$out/examples/"
[ -f LICENSE ] && cp LICENSE "$out/"
[ -f assets/logo.png ] && cp assets/logo.png "$out/"
cp -r assets/icons "$out/icons"
cp assets/quintry.ico assets/quintry.desktop "$out/"

tar -czf "dist/$name.tar.gz" -C dist "$name"
if command -v zip >/dev/null 2>&1; then
    (cd dist && zip -qr "$name.zip" "$name")
elif command -v python3 >/dev/null 2>&1; then
    # Windows-friendly archive when `zip` is not installed.
    python3 - "$name" <<'PY'
import os
import sys
import zipfile

name = sys.argv[1]
root = os.path.join("dist", name)
with zipfile.ZipFile(os.path.join("dist", name + ".zip"), "w", zipfile.ZIP_DEFLATED) as archive:
    for directory, _, files in os.walk(root):
        for file in files:
            path = os.path.join(directory, file)
            archive.write(path, os.path.relpath(path, "dist"))
PY
fi

# SHA-256 manifest for the archives (verified by scripts/verify-checksums.sh).
python3 - dist/"$name".tar.gz dist/"$name".zip <<'PYEOF'
import hashlib
import os
import sys

manifest = os.path.join(os.path.dirname(sys.argv[1]), "SHA256SUMS.txt")
current = {os.path.basename(path) for path in sys.argv[1:]}
lines = []
if os.path.exists(manifest):
    with open(manifest) as handle:
        lines = [line.rstrip("\n") for line in handle if line.strip() and line.split(None, 1)[-1].strip() not in current]
for path in sys.argv[1:]:
    if not os.path.exists(path):
        continue
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            digest.update(chunk)
    lines.append(f"{digest.hexdigest()}  {os.path.basename(path)}")

mode = "w"
with open(manifest, mode) as handle:
    handle.write("\n".join(lines) + "\n")
print(f"wrote {manifest}")
PYEOF

echo "packaged:"
ls -l dist/"$name".*
