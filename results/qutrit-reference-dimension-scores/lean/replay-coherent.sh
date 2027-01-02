#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$(realpath "${FIXED_ENV:?set FIXED_ENV to pinned Lean 4.36 root}")
L="$ROOT/lean-4.36.0-linux"; M="$ROOT/mathlib4"
test "$(git -C "$M" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(cat "$M/lean-toolchain")" = leanprover/lean4:v4.36.0
B=$(mktemp -d); mkdir "$B/NTag"; export LEAN_PATH="$B:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean'|paste -sd:):$L/lib/lean"
"$L/bin/lean" --version
echo "Mathlib $(git -C "$M" rev-parse HEAD); all NTag objects compiled from source into new empty directory."
for m in Flag Qutrit QutritDefect QutritWitness QutritPhysical QutritRank QutritGate QutritReadout QutritPhase QutritEffect QutritPOVM QutritRoot QutritHardware QutritRawGate NResAlg NResSwitch NResPoly NResSpectrum NResPhysical NResFilter NResQuad NResTwo NResPairCore NResAttain NResLift NResGate NResRange NResRotation NResEnd NResBranches NAngleLinear NAnglePhase NAngleFilter NAngleAttain NAngleGate NAnglePerfect NAngleRank NAngleCompact NAngleCap NAngleCapEq NAngleForm NAngleEdges NAngleAcute NAngleCoherent; do "$L/bin/lean" -o "$B/NTag/$m.olean" "NTag/$m.lean"; echo "PASS NTag.$m"; done
for m in AuditQutrit AuditResAll AuditCohAll; do "$L/bin/lean" -o "$B/$m.olean" "$m.lean"; echo "PASS $m"; done
echo 'EXIT 0'
