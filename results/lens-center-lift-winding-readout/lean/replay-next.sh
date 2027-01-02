#!/usr/bin/env bash
# Use a new empty build path. Never write to the Mathlib or Lean checkouts.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")" && pwd)
export MATHLIB_SRC=${MATHLIB_SRC:-$ROOT/../lean-fixed-4.36/mathlib4}
export LEAN_HOME=${LEAN_HOME:-$ROOT/../lean-fixed-4.36/lean-4.36.0-linux}
export BUILD_DIR=${BUILD_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/fw-neutral-next-XXXXXXXX")}
MATHLIB_SRC=$(realpath "$MATHLIB_SRC"); LEAN_HOME=$(realpath "$LEAN_HOME")
cd "$ROOT"
sha256sum -c SHA256SUMS
sha256sum -c NEXT-SHA256SUMS
bash replay.sh
mkdir -p "$BUILD_DIR/FWNext"; BUILD_DIR=$(realpath "$BUILD_DIR")
export LEAN_PATH="$BUILD_DIR:$MATHLIB_SRC/.lake/build/lib/lean:$(find "$MATHLIB_SRC/.lake/packages" -path '*/.lake/build/lib/lean' | sort | paste -sd:):$LEAN_HOME/lib/lean"
for m in Multi TenBound Moments Orthogonal Cells Projectors Fourier Witness Mixed Incoherent Fibers Density Sharp; do
 "$LEAN_HOME/bin/lean" -DwarningAsError=true --root="$ROOT" -o "$BUILD_DIR/FWNext/$m.olean" "FWNext/$m.lean"
 echo "PASS FWNext/$m"
done
"$LEAN_HOME/bin/lean" -DwarningAsError=true --root="$ROOT" -o "$BUILD_DIR/FWNext/Audit.olean" FWNext/Audit.lean > "$BUILD_DIR/next-axioms.log"
python3 audit-next.py "$BUILD_DIR/next-axioms.log"
echo 'PASS FWNext/Audit'
