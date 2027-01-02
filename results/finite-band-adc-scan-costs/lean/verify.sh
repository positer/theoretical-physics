#!/usr/bin/env bash
# Compile from the supplied source; never add a stale project .olean directory to LEAN_PATH.
set -euo pipefail
SRC="$(cd "$(dirname "$0")" && pwd)"
ROOT="${LEAN_FIXED_ROOT:-$SRC/../lean-fixed-4.36}"
ROOT="$(cd "$ROOT" && pwd)"
BUILD="$(mktemp -d "$SRC/rebuild-XXXXXX")"
cd "$BUILD"
cp "$SRC"/*.lean .
export LEAN_FIXED_ROOT="$ROOT"
source "$SRC/env.sh"
lean --version
echo "Mathlib $(git -C "$ROOT/mathlib4" rev-parse HEAD)"
for m in Quantizer CutGeometry Lower CommonBias Upper Grid AdaptiveLower Fixed AdaptiveUpper FiniteADC Angles AngleResults Audit; do
  echo "BEGIN $m"
  lean -o "$m.olean" "$m.lean"
  echo "PASS $m"
done
echo "ALL MODULES COMPILED"
