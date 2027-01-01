#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${FIXED_ENV:?Supply a restored pinned Lean 4.36 and mathlib4 cloud environment}"
test -s "$FIXED_ENV/mathlib4/.lake/build/lib/lean/Mathlib/RingTheory/RootsOfUnity/Complex.olean"
"$FIXED_ENV/lean-4.36.0-linux/bin/lean" --version
git -C "$FIXED_ENV/mathlib4" rev-parse HEAD
sha256sum -c frozen-35-SHA256SUMS
bash build.sh $(cat all-modules.txt)
python3 quad-verify.py
python3 switch-verify.py
python3 verify-raw.py
