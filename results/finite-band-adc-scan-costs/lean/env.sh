#!/usr/bin/env bash
set -eu
: "${LEAN_FIXED_ROOT:=$(cd "$(dirname "${BASH_SOURCE[0]}")/../lean-fixed-4.36" && pwd)}"
export PATH="$LEAN_FIXED_ROOT/lean-4.36.0-linux/bin:$PATH" LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD:$LEAN_FIXED_ROOT/mathlib4/.lake/build/lib/lean:$(find "$LEAN_FIXED_ROOT/mathlib4/.lake/packages" -type d -path '*/.lake/build/lib/lean' | paste -sd:):$LEAN_FIXED_ROOT/lean-4.36.0-linux/lib/lean"

