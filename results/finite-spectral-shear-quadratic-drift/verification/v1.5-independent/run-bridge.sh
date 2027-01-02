#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(echo "$here"/clean-*/src)
M="$here/../lean-fixed-4.36/mathlib4"; L="$here/../lean-fixed-4.36/lean-4.36.0-linux"
cd "$here"
export PATH="$L/bin:$PATH" LEAN_NUM_THREADS=1
export LEAN_PATH="$src:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean'|paste -sd:):$L/lib/lean"
lean -o RefereeBridge.olean RefereeBridge.lean
