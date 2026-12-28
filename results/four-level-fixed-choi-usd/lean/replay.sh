#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_HOME:?point to official Lean 4.36.0 distribution}"
: "${CACHE_BUILD_ROOT:?mathlib build root containing extracted locked caches}"
export PATH="$LEAN_HOME/bin:$PATH" LEAN_NUM_THREADS=2
lean --version | grep 'version 4.36.0'
export LEAN_PATH="$PWD:$CACHE_BUILD_ROOT/.lake/build/lib/lean"
for d in "$CACHE_BUILD_ROOT"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
export LEAN_PATH
mkdir -p replay
for m in D4 Lift OpenLift ArcFour ReverseFour GateCert DeviceMain Intermediate Measurement Physical Operational Flat TensorInput Cyclic CyclicOperational LoopPaper PhaseSpectrum PhaseMinimum PhasePhysical PhasePermutation Integrate PhaseOrder Triangle GaugePhysical PhaseGeneral Nec FixedIff Audit; do
 lean -o "$m.olean" "$m.lean" >"replay/$m.log" 2>&1 || { cat "replay/$m.log";exit 1; }
 echo "$m EXIT0"
done
