"""Replay the fixed formal package into a new empty project directory, then independently audit the all-probe lift."""
from pathlib import Path
import os, sys, subprocess as sp, hashlib as hh, zipfile, shutil, re, concurrent.futures as cf
from itertools import chain
here=Path(__file__).resolve().parent
z,digest,fixed=sys.argv[1:4]
assert hh.sha256(Path(z).read_bytes()).hexdigest()==digest
fixed=Path(fixed).resolve();lean=fixed/'lean-4.36.0-linux/bin/lean';mathlib=fixed/'mathlib4'
assert sp.check_output([lean,'--githash'],text=True).strip()=='611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
assert sp.check_output(['git','-C',mathlib,'rev-parse','HEAD'],text=True).strip()=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
extract=here/'unpacked';build=here/'cold-build';logs=here/'cold-logs'
for folder in (extract,build,logs): folder.mkdir(exist_ok=False)
with zipfile.ZipFile(z) as zz:
 for name in zz.namelist():
    p=Path(name);assert not p.is_absolute() and '..' not in p.parts and p.suffix not in {'.olean','.so','.bin','.exe'}
 zz.extractall(extract)
pkg=next(extract.rglob('SHA256SUMS')).parent
manifest=(pkg/'SHA256SUMS').read_text().splitlines()
for l in manifest:
 h,p=l.split(maxsplit=1);assert hh.sha256((pkg/p.strip()).read_bytes()).hexdigest()==h
print('Frozen SHA256',digest,'manifest',len(manifest),'all PASS',flush=True)
sources={p.stem:p for p in (pkg/'lean').glob('*.lean')}
assert len(sources) in {32,33}; official_n=len(sources)
assert not list(build.iterdir())
for n,p in sources.items():shutil.copyfile(p,build/p.name)
shutil.copyfile(here/'ColdAll.lean',build/'ColdAll.lean')
sources['ColdAll']=here/'ColdAll.lean'
std={'propext','Classical.choice','Quot.sound'}
for n,p in sources.items():
 assert not re.search(r'(^\s*(axiom|unsafe|opaque|run_cmd|initialize)\b|\b(sorry|sorryAx|admit|native_decide|ofReduceBool)\b)',p.read_text(),re.M),n
deps={n:set(re.findall(r'^import ([A-Za-z0-9.]+)',p.read_text(),re.M))&set(sources) for n,p in sources.items()}
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,[build, mathlib/'.lake/build/lib/lean', *sorted((mathlib/'.lake/packages').glob('*/.lake/build/lib/lean')),fixed/'lean-4.36.0-linux/lib/lean']))
def compile(n):
 run=sp.run([lean, '-o', n+'.olean',n+'.lean'],cwd=build,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
 (logs/(n+'.txt')).write_text(run.stdout)
 assert run.returncode==0,(n,run.stdout)
 assert not 'sorryAx' in run.stdout
 print('PASS',n,flush=True); return n
ok=set();ongoing={}
with cf.ThreadPoolExecutor(max_workers=3) as pool:
 while len(ok)!=len(sources):
  for n in sources.keys()-ok-set(ongoing.values()):
    if deps[n]<=ok:ongoing[pool.submit(compile,n)]=n
  assert ongoing
  complete,_=cf.wait(ongoing,return_when=cf.FIRST_COMPLETED)
  for f in complete:ok.add(f.result());ongoing.pop(f)
want=set((pkg/'receipts/expected-declarations.txt').read_text().splitlines())
for n,ww in [('FullAudit',want),('ColdAll',{'IndependentCold.simultaneous_lower','IndependentCold.all_probe_exact','IndependentCold.full_five'})]:
 got={}
 for s in (logs/(n+'.txt')).read_text().splitlines():
  ma=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)
  if ma:got[ma[1]]=set(ma[2].split(', '));continue
  ma=re.fullmatch(r"'([^']+)' does not depend on any axioms",s)
  if ma:got[ma[1]]=set()
 assert ww==set(got) and set.union(*got.values())<=std,(ww-set(got),set(got)-ww)
 print(n, len(got), 'named declarations verified',sorted(set.union(*got.values())),flush=True)
print(f'Fresh source-only {official_n}/{official_n} kernel replay and extra independent universal-index module 1/1: PASS')
