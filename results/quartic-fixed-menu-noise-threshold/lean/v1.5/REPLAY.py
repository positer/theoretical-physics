#!/usr/bin/env python3
"""Fresh source-only kernel replay. No package fetching or trust in compiled project modules."""
import sys,os,subprocess,hashlib,tempfile,re,shutil,concurrent.futures,time
from pathlib import Path
here=Path(__file__).resolve().parent
fixed=Path(os.environ['FIXED_ENV']).resolve(); M=fixed/'mathlib4'; L=fixed/'lean-4.36.0-linux'
def cap(cmd):return subprocess.check_output(cmd,text=True).strip()
assert cap(['git','-C',M,'rev-parse','HEAD'])=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
assert '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in cap([L/'bin/lean','--version'])
print(cap([L/'bin/lean','--version']),flush=True)
subprocess.run([sys.executable, here/'data/verify-interior.py'],check=True)
with tempfile.TemporaryDirectory(prefix='qfive_clean_') as tmp:
 d=Path(tmp); inp=here/'lean'
 for p in sorted(inp.glob('*.lean')):
  shutil.copyfile(p,d/p.name)
 for p in (here/'data').iterdir():
  shutil.copyfile(p,d/p.name)
 (d/'build').mkdir()
 subprocess.run([sys.executable,'gen_instances.py'],cwd=d,check=True)
 for p in (d/'build').glob('Case*.lean'):assert p.read_bytes()==(inp/p.name).read_bytes(),p
 env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,[d,M/'.lake/build/lib/lean',*sorted((M/'.lake/packages').glob('*/.lake/build/lib/lean')),L/'lib/lean']))
 P={p.stem:p for p in d.glob('*.lean')}
 dep={n:{q for q in re.findall(r'^import (\S+)',p.read_text(),re.M) if q in P} for n,p in P.items()}
 assert len(P)==33
 done=set();running={}
 def run(n):
  start=time.monotonic();result=subprocess.run([L/'bin/lean','-o',n+'.olean',P[n].name],cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  if result.returncode:raise RuntimeError(n+'\n'+result.stdout)
  if 'sorryAx' in result.stdout:raise RuntimeError('Unexpected placeholder in '+n)
  return n,result.stdout,time.monotonic()-start
 with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.getenv('JOBS','3'))) as exe:
  while len(done)<len(P):
   for n in P:
    if n not in done and n not in running.values() and dep[n]<=done:running[exe.submit(run,n)]=n
   if not running:raise ValueError('dependency cycle')
   completed,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
   for fu in completed:
    n,out,secs=fu.result();del running[fu];done.add(n)
    print(f'PASS {n} EXIT0 {secs:.2f}s',flush=True)
    if n=='FullAudit':
     want=set((here/'receipts/expected-declarations.txt').read_text().splitlines())
     seen={}
     for line in out.splitlines():
      if line.startswith("'") and ' depends on axioms: [' in line:
       name=line.split("'")[1];A=set(re.findall(r'[\w.]+',line.split('[')[1].split(']')[0]))
       assert A<={'propext','Classical.choice','Quot.sound'},(name,A);seen[name]=A
      elif ' does not depend on any axioms' in line:
       seen[line.split("'")[1]]=set()
     assert set(seen)==want,(want-set(seen),set(seen)-want)
     for name in sorted(seen):print('AUDIT',name,','.join(sorted(seen[name])) or '(none)')
     print(f'NAMED AXIOM AUDIT {len(seen)}/{len(want)} PASS',flush=True)
 print(f'CLEAN REPLAY {len(done)}/{len(P)} EXIT0',flush=True)
