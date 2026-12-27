#!/bin/bash
set -eu -o pipefail
D="$(cd "$(dirname "$0")" && pwd)"
: "${MATHLIB:?Absolute path to mathlib4 git checkout}"
: "${LEAN_HOME:?Absolute path to lean-4.35.0-linux}"
export PATH="$LEAN_HOME/bin:$PATH"
cd "$MATHLIB"
test "$(git rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
cmp "$D/legacy/mathlib-lake-manifest.json" "$MATHLIB/lake-manifest.json"
"$LEAN_HOME/bin/lean" --version | grep 'version 4.35.0'
MP="$(lake env printenv LEAN_PATH)"
B="${BUILD:-$(mktemp -d)}"
mkdir -p "$B";cp "$D"/src/*.lean "$B/"
mods="PhaseSpectrum PhaseMinimum PhasePhysical PhasePermutation PhaseOrder PhaseDomain PhaseGeneral PhaseBranches PhaseExist PhaseRealize PhaseMain PhaseExample PhaseGauge PhaseInvariants PhaseEndpoints PhaseAudit"
if [ -n "${REUSE_VERIFIED_LEGACY:-}" ]; then
  for f in "$D"/legacy/*.lean; do cmp "$f" "$REUSE_VERIFIED_LEGACY/$(basename "$f")"; done
  export LEAN_PATH="$B:$REUSE_VERIFIED_LEGACY:$MP"
else
  cp "$D"/legacy/*.lean "$B/"
  export LEAN_PATH="$B:$MP"
  mods="Measurement Physical OrderedPairs SpectrumScalars RealKernel ComplexBridge Upper Operational ChoiExact Flat TensorInput Cyclic CyclicOperational Reversal ChoiDevice LoopPaper Triangle GaugePhysical Spatial Endpoint Multiplicity AuditComplete $mods"
fi
cd "$B"
for n in $mods; do
  if "$LEAN_HOME/bin/lean" -R "$B" -o "$n.olean" "$n.lean" > "$n.replay.log" 2>&1; then
    echo "$n 0"
  else
    e=$?;cat "$n.replay.log";echo "$n $e";exit "$e"
  fi
done
python3 - "$B/PhaseAudit.replay.log" "$D/evidence/declarations.tsv" <<'PY'
import csv,re,sys
rows=list(csv.DictReader(open(sys.argv[2]),delimiter='\t'));log=open(sys.argv[1]).read().splitlines()
assert len(rows)==len(log)
for r,l in zip(rows,log):
 assert l.startswith("'"+r['qualified_name']+"' "),l
 ax=re.search(r"depends on axioms: \[(.*)\]",l)
 assert (set(ax[1].split(', '))<={'propext','Classical.choice','Quot.sound'}) if ax else ('does not depend on any axioms' in l),l
print('Audited',len(rows),'new authored declarations,',sum(r['kind']=='theorem' for r in rows),'named theorems; no other axioms.')
PY
