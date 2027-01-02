#!/usr/bin/env bash
# Prerequisites: frozen 77-unit source package and pinned prebuilt dependencies;
# read-only Git checkout with public v1.3 commit available.
# Set FIXED_ENV, FROZEN_ZIP (absolute), BASELINE_REPO (absolute).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
: "${FIXED_ENV:?}" "${FROZEN_ZIP:?}" "${BASELINE_REPO:?}"
OUT="$(mktemp -d)"; echo "independent replay: $OUT"
mkdir -p "$OUT/source" "$OUT/review"; unzip -q "$FROZEN_ZIP" -d "$OUT/source"
cp "$HERE"/{ReviewStrongAll.lean,ReviewCorollaries.lean,ReviewDCExt.lean,independent-numeric.py,audit-full.py} "$OUT/review/"
cd "$OUT/review"
python3 audit-full.py "$OUT/source" "$BASELINE_REPO" "$FIXED_ENV" "$FROZEN_ZIP" .
(cd "$OUT/source"; bash replay.sh)
M="$FIXED_ENV/mathlib4"; L="$FIXED_ENV/lean-4.36.0-linux"
export PATH="$L/bin:$PATH" LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$OUT/source:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd:):$L/lib/lean"
lean AllAudited.lean >all-axioms.log
lean -o ReviewCorollaries.olean ReviewCorollaries.lean > review-corollaries.log
lean -o ReviewStrongAll.olean ReviewStrongAll.lean > strong-all.log
lean ReviewDCExt.lean > dc-extension.log
python3 independent-numeric.py > independent-numeric.json
for f in all-axioms.log review-corollaries.log strong-all.log dc-extension.log independent-numeric.json; do cmp "$f" "$HERE/$f"; done
echo "PASS: 77 archive units; 590 declarations; 3 extra review units, 16 distinct theorem checks."
