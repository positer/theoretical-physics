#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
: "${MATHLIB_SRC:=$ROOT/../lean-fixed-4.36/mathlib4}"
: "${LEAN_HOME:=$ROOT/../lean-fixed-4.36/lean-4.36.0-linux}"
: "${BUILD_DIR:=$(mktemp -d "${TMPDIR:-/tmp}/fw-march05-XXXXXXXX")}"
MATHLIB_SRC=$(realpath "$MATHLIB_SRC"); LEAN_HOME=$(realpath "$LEAN_HOME")
mkdir -p "$BUILD_DIR/FW"
BUILD_DIR=$(realpath "$BUILD_DIR")
test -z "$(find "$BUILD_DIR" -name '*.olean' -print -quit)" || { echo "Choose a clean BUILD_DIR"; exit 2; }
pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$MATHLIB_SRC" rev-parse HEAD)" = "$pin"
"$LEAN_HOME/bin/lean" --version | grep 'version 4.36.0,'
export PATH="$LEAN_HOME/bin:$PATH"
export LEAN_PATH="$BUILD_DIR:$MATHLIB_SRC/.lake/build/lib/lean:$(find "$MATHLIB_SRC/.lake/packages" -path '*/.lake/build/lib/lean' | sort | paste -sd:):$LEAN_HOME/lib/lean"
cd "$ROOT"
modules=(Base Detector Holonomy Optimal Fibers Paths Effects Blind Nine DFT Resource Uniform Endpoints TwoBudget Geometry Singlet Restricted Core)
for m in "${modules[@]}"; do
  "$LEAN_HOME/bin/lean" -DwarningAsError=true --root="$ROOT" -o "$BUILD_DIR/FW/$m.olean" "FW/$m.lean"
  echo "PASS FW/$m"
done
"$LEAN_HOME/bin/lean" -DwarningAsError=true --root="$ROOT" -o "$BUILD_DIR/FW/Audit.olean" FW/Audit.lean > "$BUILD_DIR/axioms.log"
python3 audit.py "$BUILD_DIR/axioms.log"
echo "PASS FW/Audit.lean"
echo "CLEAN BUILD: $BUILD_DIR"
