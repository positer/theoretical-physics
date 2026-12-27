#!/bin/bash
set -euo pipefail
D="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
: "${MATHLIB:?set MATHLIB to pinned mathlib checkout}"
: "${LEAN_HOME:?set LEAN_HOME to official Lean 4.35.0}"
export PATH="$LEAN_HOME/bin:$PATH"
if [ "$(git -C "$MATHLIB" rev-parse HEAD)" != 56a005855ea17e0b0958f73ec801ae140b0a1679 ]; then echo 'Incorrect mathlib revision' >&2; exit 1; fi
cmp "$D/mathlib-lake-manifest.json" "$MATHLIB/lake-manifest.json"
"$LEAN_HOME/bin/lean" --version
cd "$MATHLIB"
export LEAN_PATH="$D:$(lake env printenv LEAN_PATH)"
for n in Measurement Physical OrderedPairs SpectrumScalars RealKernel ComplexBridge Upper Operational Audit; do
  "$LEAN_HOME/bin/lean" -R "$D" -o "$D/$n.olean" "$D/$n.lean" > "$D/$n.replay.log" 2>&1
  printf '%s EXIT 0\n' "$n"
done
