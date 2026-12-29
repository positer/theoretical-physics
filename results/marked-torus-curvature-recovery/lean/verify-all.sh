#!/bin/sh
# FIXED_ENV contains exact lean-4.36.0-linux/ and mathlib4/ (with its compiled official import closure).
set -eu
cd "$(dirname "$0")"
F="${FIXED_ENV:?Set FIXED_ENV to absolute path of the fixed environment.}"
L="$F/lean-4.36.0-linux"
M="$F/mathlib4"
P="$PWD"
for x in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible; do P="$P:$M/.lake/packages/$x/.lake/build/lib/lean"; done
export LEAN_PATH="$P:$M/.lake/build/lib/lean:$L/lib/lean" LEAN_NUM_THREADS=2
if find . -maxdepth 1 -name '*.olean' | grep -q .; then echo "ERROR: clean rebuild requires no local .olean" >&2; exit 2; fi
"$L/bin/lean" --version
echo "clock: $(date -u +%FT%TZ)"
echo "mathlib: $(git -C "$M" rev-parse HEAD)"
echo "lake manifest, source check:"; (cd "$M" && sha256sum lake-manifest.json)
for m in Packet TorusBridge RealMetric BoxReadout BoxIndex Rectangle Translated Measured ExactMoment FourModes Direct Witness CutModel CutWitness Decode OpBound Sqrt Stability Boundary SafeRead; do
  echo "lean -DwarningAsError=true -o $m.olean $m.lean"
  "$L/bin/lean" -DwarningAsError=true -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }
  cat "$m.log"
  echo "EXIT0:$m"
done
