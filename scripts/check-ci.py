#!/usr/bin/env python3
"""Structural checks for .github/workflows/ci.yml.

There is no YAML parser in this offline environment, so this verifies the
invariants the release gate cares about: no tabs, required steps present on
both platforms, correct target overrides, and no failure silencing. It is NOT
a YAML validation and NOT a substitute for an actual Actions run.
"""

import os
import sys

WORKFLOW = os.path.join(".github", "workflows", "ci.yml")

REQUIRED = [
    "cargo fmt --all -- --check",
    "cargo clippy --workspace --all-targets -- -D warnings",
    "cargo test --workspace",
    "cargo build --release -p qsc",
    "package.sh",
    "package-windows.bat",
    "x86_64-pc-windows-msvc",
    "x86_64-unknown-linux-musl",
    "rustup target add x86_64-unknown-linux-musl",
    "crt-static",
    "upload-artifact",
    "CARGO_BUILD_TARGET",
]


def main() -> int:
    with open(WORKFLOW) as handle:
        text = handle.read()
    failures = []
    if "\t" in text:
        failures.append("workflow contains tab characters (invalid YAML indentation)")
    for needle in REQUIRED:
        if needle not in text:
            failures.append(f"missing required content: {needle!r}")
    if "continue-on-error" in text:
        failures.append("workflow must not use continue-on-error")
    if "pull_request" not in text or "push" not in text:
        failures.append("workflow must trigger on push and pull_request")
    for job in ("lint:", "test-linux:", "test-windows:"):
        if job not in text:
            failures.append(f"missing job: {job}")
    if failures:
        for failure in failures:
            print(f"FAIL {failure}")
        return 1
    print("CI workflow structural checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
