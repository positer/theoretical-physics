"""Referee-side independent clean Lean dependency rebuild; takes the sealed source ZIP."""
from pathlib import Path
from io import BytesIO
from zipfile import ZipFile
import hashlib,re,json,os,subprocess,sys,concurrent.futures as fut,collections
S=Path(__file__).resolve().parent; ROOT=S.parent
M=ROOT/'lean-fixed-4.36/mathlib4'; L=ROOT/'lean-fixed-4.36/lean-4.36.0-linux'
package=Path(sys.argv[1]).resolve(); W=S/('clean-'+hashlib.sha256(package.read_bytes()).hexdigest()[:10]); W.mkdir(exist_ok=True)
src=W/'src';src.mkdir(exist_ok=True); assert not list(src.glob('*.olean')); log=W/'logs';log.mkdir(exist_ok=True)
with ZipFile(S/'finite-spectral-shear-v1.4-source.zip') as z0:
 oldzip=next(i for i in z0.namelist() if i.endswith('/finite-spectral-shear-v1.4-Lean4-source.zip')); old=ZipFile(BytesIO(z0.read(oldzip)))
orig={Path(k).stem:old.read(k) for k in old.namelist() if k.endswith('.lean')}; assert len(orig)==77
with ZipFile(package) as z:
 assert len(z.namelist())==len(set(z.namelist()))
 assert not any(Path(n).suffix in {'.olean','.ir','.so','.o','.ilean'} for n in z.namelist())
 contents={}
 for n in z.namelist():
  if not n.endswith('.lean'):continue
  stem=Path(n).stem; assert stem not in contents,stem
  contents[stem]=z.read(n)
old_present=orig.keys()&contents.keys(); assert old_present
for n in old_present: assert orig[n]==contents[n],n
# Clean source tree: only the .lean files below, no package-provided artifacts.
source_table={}
for n,b in contents.items():
 (src/(n+'.lean')).write_bytes(b);source_table[n]=hashlib.sha256(b).hexdigest()
env=dict(os.environ,PATH=str(L/'bin')+':'+os.environ['PATH'],LEAN_NUM_THREADS='1',LEAN_PATH=':'.join([str(src),str(M/'.lake/build/lib/lean')]+list(map(str,(M/'.lake/packages').glob('*/.lake/build/lib/lean')))+[str(L/'lib/lean')]))
deps={k:set(re.findall(r'^\s*import\s+([\w.]+)',b.decode(),re.M))&set(contents) for k,b in contents.items()}
def stripcomments(t):
 # Project names and source use simple namespace declarations. Do not rely on comments for axiom scans.
 u=[];i=0; depth=0
 while i<len(t):
  if t.startswith('/-',i):depth+=1;i+=2;continue
  if depth:
   if t.startswith('-/',i):depth-=1;i+=2;continue
   if t[i]=='\n':u.append('\n')
   i+=1;continue
  if t.startswith('--',i):i=t.find('\n',i);i=len(t) if i==-1 else i;continue
  u.append(t[i]);i+=1
 assert depth==0
 return ''.join(u)
decl=[]
for n,b in contents.items():
 clean=stripcomments(b.decode()); active_ns=[]
 for ix,line in enumerate(clean.splitlines(),1):
  line=re.sub(r'#print\s+axioms','',line)
  assert not re.search(r'\b(?:sorryAx|admitAx|sorry|admit|axiom|axioms|opaque|unsafe|implemented_by|native_decide|extern|run_tac|run_cmd|initialize|elab|macro|syntax)\b',line),(n,ix,line)
 ns=re.findall(r'^namespace\s+([\w.]+)\s*$',clean,re.M);assert len(set(ns))<=1,(n,ns)
 prefix=ns[0]+'.' if ns else ''
 pat=r"^\s*(?:@\[[^\]]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([\w\u0080-\uffff\x27.]+)"
 for kind,name in re.findall(pat,clean,re.M):decl.append((n,kind,prefix+name))
assert len(set(t[2] for t in decl))==len(decl)
records={}
def build(n):
 run=subprocess.run([str(L/'bin/lean'),'-o',n+'.olean',n+'.lean'],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (log/(n+'.log')).write_bytes(run.stdout)
 if run.returncode:raise ValueError((n,run.stdout.decode()))
 return n
ready=set();left=set(contents);busy={}
with fut.ThreadPoolExecutor(4) as pool:
 while left or busy:
  for n in sorted(left.copy()):
   if len(busy)>=4:break
   if deps[n]<=ready:left.remove(n);busy[pool.submit(build,n)]=n
  if not busy:raise ValueError(('cycle',left))
  done,_=fut.wait(busy,return_when=fut.FIRST_COMPLETED)
  for f in done:ready.add(f.result());busy.pop(f)
  print(f'{len(ready)}/{len(contents)}',flush=True)
(src/'RefereeAllAxioms.lean').write_text('\n'.join('import '+n for n in sorted(contents))+'\n'+'\n'.join('#print axioms '+d for _,_,d in decl)+'\n')
r=subprocess.run([str(L/'bin/lean'),'RefereeAllAxioms.lean'],cwd=src,env=env,capture_output=True);assert r.returncode==0,r
out=r.stdout.decode(); (W/'all-axioms.log').write_text(out)
res=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out)
assert len(res)==len(decl),(len(res),len(decl))
ax={a.strip() for _,lst in res for a in lst.split(',') if a.strip()};assert ax<={'propext','Classical.choice','Quot.sound'},ax
(W/'source-hashes.json').write_text(json.dumps(source_table,indent=2)+'\n')
(W/'all-declarations.tsv').write_text('\n'.join('\t'.join(d) for d in decl)+'\n')
baseline=[d for d in decl if d[0] in orig];increment=[d for d in decl if d[0] not in orig]
info={'frozen_sha256':hashlib.sha256(package.read_bytes()).hexdigest(),'clean_verified':len(ready),'byte_identical_old':len(old_present),'unchanged_prior_modules_outside_this_closure':sorted(orig.keys()-contents.keys()),'new_units':len(ready)-len(old_present),'all_named':len(decl),'all_theorems':sum(kind in ['theorem','lemma'] for _,kind,_ in decl),'new_named':len(increment),'new_theorems':sum(kind in ['theorem','lemma'] for _,kind,_ in increment),'axioms':sorted(ax)}
(W/'audit-result.json').write_text(json.dumps(info,indent=2)+'\n');print(json.dumps(info,indent=2))
