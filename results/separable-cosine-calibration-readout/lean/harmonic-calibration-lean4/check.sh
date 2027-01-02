#!/usr/bin/env bash
# Direct, per-file kernel check in an isolated project directory.
# Prerequisite: fixed Lean/Mathlib paths in the environment, or use Lake.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?Set LEAN_BIN to the pinned Lean compiler executable.}"
: "${LEAN_PATH:?Set LEAN_PATH to the pinned Mathlib, dependency and Lean search paths.}"
out="${BUILD_DIR:-$PWD/.build}"
mkdir -p "$out"
export LEAN_PATH="$out:$LEAN_PATH"
"$LEAN_BIN" --version
for m in Core Model Grid Regular Parity Cross Examples Calibration Compact Results Audit; do
  "$LEAN_BIN" -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
  printf 'PASS %s\n' "$m"
done
