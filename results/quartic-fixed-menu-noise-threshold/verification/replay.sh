#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/../lean" && pwd)
mathlib=$(cd "${1:?provide absolute path to pinned Mathlib checkout}" && pwd)
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
cmp "$src/lake-manifest.json" "$mathlib/lake-manifest.json"
cmp "$src/lean-toolchain" "$mathlib/lean-toolchain"
work=$(mktemp -d "${TMPDIR:-/tmp}/quartic-switch-v11-lean.XXXXXXXX")
cp "$src"/*.lean "$work/"
cp "$here/order.txt" "$work/"
cd "$mathlib"
lake env bash -euc '
  exe=$(command -v lean)
  "$exe" --version | grep -F "version 4.36.0"
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  while IFS= read -r m; do
    "$exe" -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
    echo "$m EXIT=0"
  done < order.txt
' _ "$work"
python3 - "$work" <<'PY'
import pathlib,re,sys
w=pathlib.Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}
for name in ('belowCut','sharpLow','exactPhaseDiagram'):
 text=(w/'ThresholdExact.log').read_text()
 hit=re.search(r"'SACQTwoRead\.FiniteNoise\.Lower\."+name+r"' depends on axioms: \[([^\]]*)\]",text)
 assert hit and set(x.strip() for x in hit[1].split(',') if x.strip())<=allowed, name
audit=(w/'TwoNearAudit.log').read_text()
entries=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",audit)
assert len(entries)==36, len(entries)
for name,axioms in entries:
 assert set(x.strip() for x in axioms.split(',') if x.strip())<=allowed, name
for n in ('exactPhysical','noiseIndexed','exactNewWindow','endpointBrackets'):
 assert any(name.endswith('.'+n) for name,_ in entries),n
print("Final old theorem and all 36 new declaration audits match permitted standard axioms.")
PY
printf 'Clean replay complete. Logs: %s\n' "$work"

