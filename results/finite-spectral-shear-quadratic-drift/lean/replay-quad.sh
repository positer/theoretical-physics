#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export FIXED_ENV="${FIXED_ENV:-$PWD/../lean-fixed-4.36}"
bash bootstrap.sh Mathlib.RingTheory.RootsOfUnity.Complex
python3 quad-audit.py
bash build.sh $(cat modules.txt)
python3 quad-verify.py
