#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export FIXED_ENV="${FIXED_ENV:-$PWD/../lean-fixed-4.36}"
if [ ! -s "$FIXED_ENV/mathlib4/.lake/build/lib/lean/Mathlib/RingTheory/RootsOfUnity/Complex.olean" ]; then
 bash bootstrap.sh Mathlib.RingTheory.RootsOfUnity.Complex
fi
python3 quad-audit.py
bash build.sh $(cat modules.txt)
python3 quad-verify.py
python3 switch-audit.py
bash build.sh SwitchModel SwitchLower SwitchClass SwitchLifts SwitchPhysical SwitchVector SwitchBest SwitchAudit
python3 switch-verify.py
