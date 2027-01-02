#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "$src"
leanbin="$(lake env which lean)"
lp="$(lake env printenv LEAN_PATH)"
lp="$(python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$lp")"
build="$(mktemp -d "$src/replay-XXXXXX")"
cd "$build"; cp "$src"/*.lean .
export LEAN_PATH="$PWD:$lp"
"$leanbin" --version
for m in Quantizer CutGeometry Lower CommonBias Upper Grid AdaptiveLower Fixed AdaptiveUpper FiniteADC Angles AngleResults Audit; do
  echo "BEGIN $m"
  "$leanbin" -o "$m.olean" "$m.lean"
  echo "PASS $m"
done
echo "ALL MODULES COMPILED"

