#!/usr/bin/env bash
set -eu
F=${FIXED_ENV:-"$PWD/../penrose-formal-draft/fixed-env"}
L="$F/lean-4.36.0-linux"; M="$F/mathlib4"
export LEAN_PATH="$PWD:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd:):$L/lib/lean" LEAN_NUM_THREADS=2
for x in "$@"; do
  rc=0; "$L/bin/lean" -o "$x.olean" "$x.lean" > "$x.log" 2>&1 || rc=$?
  echo "EXIT=$rc" >> "$x.log"; cat "$x.log"; [ "$rc" = 0 ] || exit "$rc"
done
