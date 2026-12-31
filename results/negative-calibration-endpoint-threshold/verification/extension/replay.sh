#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/../../lean" && pwd)
mathlib=$(cd "${1:?provide a pinned Mathlib checkout}" && pwd)
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
cmp "$src/lake-manifest.json" "$mathlib/lake-manifest.json"
cmp "$src/lean-toolchain" "$mathlib/lean-toolchain"
work=$(mktemp -d "${TMPDIR:-/tmp}/negative-calibration-extension.XXXXXXXX")
cp "$src"/*.lean "$work/"
cp "$here/audit_all.py" "$here/predecessor-source-sha256.txt" "$work/"
cd "$work"
sha256sum -c predecessor-source-sha256.txt
cp AllAudit.lean AllAudit.frozen
cd "$mathlib"
lake env bash -euc '
  exe=$(command -v lean)
  "$exe" --version | grep -F "version 4.36.0"
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for m in Product Actual Words Triple Oracle Small Exact Coverage Det CalLaw CalRule AllNP AllBridge AllCross AllMinimax AllGatesBase AllUnique AllGates AllFirst; do
    "$exe" -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log"; exit 1; }
    echo "$m EXIT=0"
  done
  python3 audit_all.py
  cmp AllAudit.lean AllAudit.frozen
  "$exe" AllAudit.lean > AllAudit.log 2>&1 || { cat AllAudit.log; exit 1; }
  echo "AllAudit EXIT=0"
  python3 audit_all.py --check
' _ "$work"
printf 'Clean extension replay complete. Logs: %s\n' "$work"
