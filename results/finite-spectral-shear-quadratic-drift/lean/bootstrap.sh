#!/usr/bin/env bash
# Restore the previously checked Linux x86_64 toolchain and exact Mathlib closure
# on the Dot cloud execution environment only. Args are additional Mathlib module names.
set -Eeuo pipefail
ROOT="${FIXED_ENV:-$PWD/lean-fixed-4.36}"
[[ "$(uname -m)" == "x86_64" && "$(uname -s)" == "Linux" ]] || { echo 'Linux x86_64 required'; exit 2; }
mkdir -p "$ROOT"
ROOT="$(realpath "$ROOT")"
case "$ROOT" in /workspace/scratch/*|/workspace/shared/*) ;; *) echo 'Refusing non-cloud workspace path'; exit 2;; esac
exec 9>"$ROOT/.bootstrap.lock"; flock 9
exec > >(tee -a "$ROOT/bootstrap-run.log") 2>&1
date -u; df -h "$ROOT"
L="$ROOT/lean-4.36.0-linux"; M="$ROOT/mathlib4"
SHA=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
MREV=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
check_lean() {
  [ -x "$L/bin/lean" ] && [ -x "$L/bin/lake" ] &&
  printf '%s  %s\n' db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00 "$L/bin/lean" | sha256sum -c - &&
  printf '%s  %s\n' 42678ccbc2605e2f892540dc7236e009fdd1224e823d104dfd72725d2f1a52d2 "$L/bin/lake" | sha256sum -c -
}
if ! check_lean; then
  [ ! -e "$L" ] || { echo "Existing incomplete or altered toolchain; inspect before replacing."; exit 3; }
  if [ ! -f "$ROOT/lean.tar.zst" ]; then
    avail=$(df -Pk "$ROOT" | awk 'NR==2{print $4}')
    [ "$avail" -ge 7000000 ] || { echo 'Insufficient free disk for toolchain and baseline closure'; exit 4; }
    curl -fL --retry 3 --retry-delay 2 --max-time 600 -o "$ROOT/lean.tar.zst.part" https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst
    printf '%s  %s\n' "$SHA" "$ROOT/lean.tar.zst.part" | sha256sum -c -
    mv "$ROOT/lean.tar.zst.part" "$ROOT/lean.tar.zst"
  fi
  printf '%s  %s\n' "$SHA" "$ROOT/lean.tar.zst" | sha256sum -c -
  zstd -t "$ROOT/lean.tar.zst"
  tar --zstd -xf "$ROOT/lean.tar.zst" -C "$ROOT"
  check_lean
fi
export PATH="$L/bin:$PATH" LEAN_NUM_THREADS=2 MATHLIB_CACHE_DIR="$ROOT/mathlib-cache" XDG_CACHE_HOME="$ROOT/xdg-cache"
mkdir -p "$MATHLIB_CACHE_DIR" "$XDG_CACHE_HOME"
lean --version; lake --version
if [ ! -d "$M/.git" ]; then
  git init -q "$M"; git -C "$M" remote add origin https://github.com/leanprover-community/mathlib4.git
fi
if [ "$(git -C "$M" rev-parse --verify HEAD 2>/dev/null || true)" != "$MREV" ]; then
  [ -z "$(git -C "$M" status --porcelain)" ] || { echo 'Existing mathlib worktree has local changes; stop'; exit 5; }
  git -C "$M" fetch --depth=1 origin "$MREV"; git -C "$M" checkout --detach FETCH_HEAD
fi
test "$(git -C "$M" rev-parse HEAD)" = "$MREV"
test "$(cat "$M/lean-toolchain")" = leanprover/lean4:v4.36.0
printf '%s  %s\n' 11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5 "$M/lake-manifest.json" | sha256sum -c -
export M
python3 - <<'PY'
import json,os,pathlib,subprocess,concurrent.futures
m=pathlib.Path(os.environ['M'])
manifest=json.loads((m/'lake-manifest.json').read_text())
r=m/'.lake/packages'
r.mkdir(parents=True,exist_ok=True)
def process(d):
 p=r/d['name']; p.mkdir(exist_ok=True)
 def git(*args): subprocess.run(['git','-C',str(p),*args],check=True)
 def out(*args): return subprocess.check_output(['git','-C',str(p),*args],text=True).strip()
 if not (p/'.git').exists(): git('init','-q');git('remote','add','origin',d['url'])
 try: h=out('rev-parse','--verify','HEAD')
 except subprocess.CalledProcessError: h=''
 if h!=d['rev']:
  if out('status','--porcelain'): raise RuntimeError('Local changes in '+str(p))
  if out('remote','get-url','origin')!=d['url']: raise RuntimeError('Upstream mismatch '+str(p))
  git('fetch','--depth=1','origin',d['rev']);git('checkout','--detach','FETCH_HEAD')
 assert out('rev-parse','HEAD')==d['rev']
 print(d['name'],d['rev'],flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool: list(pool.map(process,manifest['packages']))
PY
# Only fetch the baseline and explicitly requested additional imports.
cd "$M"
lake exe cache get --cache-from=master Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring "$@"
cd "$ROOT"
cat > SmokeMathlib.lean <<'LEAN'
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring
theorem bootstrap_sanity (x : ℝ) : (x + 1)^2 = x^2 + 2*x + 1 := by ring
#print axioms bootstrap_sanity
LEAN
export LEAN_PATH="$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean' | paste -sd:):$L/lib/lean"
lean SmokeMathlib.lean
printf 'RESTORED %s\n' "$(date -u +%FT%TZ)"
df -h "$ROOT"
