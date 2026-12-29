#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")/../lean" && pwd)
mathlib=$(cd "${1:?provide absolute path to pinned Mathlib checkout}" && pwd)
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
cmp "$src/lake-manifest.json" "$mathlib/lake-manifest.json"
cmp "$src/lean-toolchain" "$mathlib/lean-toolchain"
work=$(mktemp -d "${TMPDIR:-/tmp}/quartic-lean-replay.XXXXXXXX")
cp "$src"/*.lean "$work/"
cd "$mathlib"
lake env bash -euc '
  exe=$(command -v lean)
  "$exe" --version | grep -F "version 4.36.0"
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for m in Radius RealAdapter Quartic Hardware Sharp ZSupport Zero Chord Actual Decoder Gate Closed Branch Root Signed Dual Design Inverse Full; do
    "$exe" -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
    echo "$m EXIT=0"
  done
' _ "$work"
python3 - "$work" <<'PY'
import pathlib,re,sys
w=pathlib.Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}
for m in 'Signed Dual Design Inverse Full'.split():
 text=(w/f'{m}.lean').read_text()
 logs=(w/f'{m}.log').read_text()
 for th in re.findall(r'(?m)^theorem\s+(\w+)',text):
  hit=re.search("'SACQOuter\\."+th+r"' depends on axioms: \[([^\]]*)\]",logs)
  assert hit and set(hit[1].split(', '))<=allowed, (m,th)
print("Five closure modules: all 26 named theorem axiom diagnostics checked.")
PY
printf 'Clean replay complete. Logs: %s\n' "$work"
