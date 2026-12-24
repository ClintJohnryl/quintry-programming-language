#!/usr/bin/env bash
# Verifies every archive listed in dist/SHA256SUMS.txt.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 - <<'PYEOF'
import hashlib
import os
import sys

manifest = os.path.join("dist", "SHA256SUMS.txt")
if not os.path.exists(manifest):
    print(f"error: {manifest} not found", file=sys.stderr)
    sys.exit(1)

failures = 0
for line in open(manifest):
    line = line.strip()
    if not line:
        continue
    expected, name = line.split(None, 1)
    path = os.path.join("dist", name.strip())
    if not os.path.exists(path):
        print(f"MISSING {name}")
        failures += 1
        continue
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            digest.update(chunk)
    if digest.hexdigest() == expected:
        print(f"OK      {name}")
    else:
        print(f"FAILED  {name}: expected {expected}, got {digest.hexdigest()}")
        failures += 1

sys.exit(1 if failures else 0)
PYEOF
