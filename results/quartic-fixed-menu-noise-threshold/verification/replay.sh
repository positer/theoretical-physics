#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
m=$(cd "${1:?fixed mathlib checkout required}" && pwd)
test "$(git -C "$m" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
cmp "$root/lean/lake-manifest.json" "$m/lake-manifest.json"
cmp "$root/lean/lean-toolchain" "$m/lean-toolchain"
work=$(mktemp -d "${TMPDIR:-/tmp}/quartic-three-XXXXXXXX")
mkdir -p "$work/logs"
cp "$root"/lean/*.lean "$work"
cp "$root/verification/v1.4-order.txt" "$work/order.txt"
cd "$m"
lake env bash -ec '
 exe=$(command -v lean)
 "$exe" --version | grep "4.36.0"
 cd "$1"; export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=3
 while IFS= read -r name; do
  "$exe" -o "$name.olean" "$name.lean" >"logs/$name.log" 2>&1 || { cat "logs/$name.log"; exit 1; }
  printf "%s\t0\n" "$name" | tee -a receipt.tsv
 done < order.txt
' _ "$work"
python3 - "$work" <<'PY'
from pathlib import Path
import sys,re
w=Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}
audit=list(w.glob('*Audit.lean'))
for f in audit:
 text=f.read_text(); journal=(w/'logs'/(f.stem+'.log')).read_text()
 for n in re.findall(r'^#print axioms ([\w.]+)',text,re.M):
  if '.' not in n: continue  # old baseline audit uses a namespace opening
  a=re.search(r"'"+re.escape(n)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",journal)
  assert a,n
  used=set(x.strip() for x in (a[1] or '').split(',') if x.strip())
  assert used<=allowed,(n,used)
for f in w.glob('*.lean'):
 text=re.sub(r'/\-.*?\-/|--[^\n]*','',f.read_text(),flags=re.S)
 assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe)\b',text),f
for f in (w/'logs').glob('*.log'):
 t=f.read_text();assert 'sorryAx' not in t and 'error:' not in t, f
print('Kernel checks, source guard and new declaration audit PASS.')
PY
echo "CLEAN_WORK=$work"
