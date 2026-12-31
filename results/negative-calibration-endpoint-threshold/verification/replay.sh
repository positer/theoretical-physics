#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/../lean" && pwd)
mathlib=$(cd "${1:?provide a pinned Mathlib checkout}" && pwd)
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
cmp "$src/lake-manifest.json" "$mathlib/lake-manifest.json"
cmp "$src/lean-toolchain" "$mathlib/lean-toolchain"
work=$(mktemp -d "${TMPDIR:-/tmp}/negative-calibration.XXXXXXXX")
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
s=(pathlib.Path(sys.argv[1])/'ProofAudit.log').read_text()
allowed={'propext','Classical.choice','Quot.sound'}
lines=[l for l in s.splitlines() if 'depends on axioms:' in l or 'does not depend on any axioms' in l]
assert len(lines)==214, len(lines)
for l in lines:
    if 'depends on axioms:' in l:
        match=re.search(r'\[([^\]]*)\]$',l)
        assert match and set(x.strip() for x in match[1].split(',') if x.strip())<=allowed,l
for name in ('CalLaw.minimax','CalLaw.exact_error','CalLaw.all_lower','CalLaw.strict_after_seven','CalLaw.nonsharp'):
    assert any(l.startswith("'" + name + "'") for l in lines),name
print("214 declarations audited; only standard axioms.")
PY
printf 'Clean replay complete. Logs: %s\n' "$work"
