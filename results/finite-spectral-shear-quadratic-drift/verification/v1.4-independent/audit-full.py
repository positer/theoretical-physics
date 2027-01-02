#!/usr/bin/env python3
"""Independent named-declaration audit. From extracted core, e.g. python /absolute/evidence/audit.py src repo fixeddir core.zip evidence"""
import pathlib as P, hashlib, json, re, sys, subprocess, zipfile, os
from collections import Counter
S,repo,M,z,E = map(lambda x:P.Path(x).resolve(),sys.argv[1:])
E.mkdir(parents=True,exist_ok=True)
old="9a02f773d55061b9e1072c8a6fac69075a7030f1"
oldsub="results/finite-spectral-shear-quadratic-drift/lean/"
def run(*args): return subprocess.check_output(list(map(str,args)))
def H(x): return hashlib.sha256(x).hexdigest()
expected="e5c5fa8f0460af8ed39de5baaa3e151468226597a77fd0671afebe3608b6791d"
assert H(z.read_bytes())==expected
oldnames=(S/"calibrated-v13-order.txt").read_text().split()
newnames=(S/"new-order.txt").read_text().split()
assert set(S.glob("*.lean"))=={S/(n+".lean") for n in oldnames+newnames}
assert len(oldnames)==len(set(oldnames))==62 and len(newnames)==len(set(newnames))==15
assert set(oldnames).isdisjoint(newnames)
assert run('git','-C',repo,'show',old+':'+oldsub+'calibrated-v13-order.txt')==(S/'calibrated-v13-order.txt').read_bytes()
mhead=run('git','-C',M/'mathlib4','rev-parse','HEAD').decode().strip()
assert mhead=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
lv=run(M/'lean-4.36.0-linux/bin/lean','--version').decode().strip()
dep={p.name:run('git','-C',p,'rev-parse','HEAD').decode().strip() for p in (M/'mathlib4/.lake/packages').iterdir() if (p/'.git').exists()}
mmani=json.loads(run('git','-C',repo,'show',old+':'+oldsub+'mathlib-lake-manifest.json'))
for p in mmani['packages']:
 assert dep[p['name']]==p['rev'],(p,dep)
zinfo=zipfile.ZipFile(z)
assert len(zinfo.namelist())==len(set(zinfo.namelist()))
assert not any(name.endswith(('.olean','.ir','.so','.o','.ilean')) for name in zinfo.namelist())
hashes=[]; oldrows=[]; declarations=[]; findings=[]
for n in oldnames+newnames:
 f=n+'.lean'; bs=(S/f).read_bytes(); sha=H(bs); assert zinfo.read(f)==bs
 hashes.append(f'{sha}  {f}')
 if n in oldnames:
  g=run('git','-C',repo,'show',old+':'+oldsub+f)
  assert g==bs,f
  oldrows.append((f,H(g),sha))
 content=bs.decode()
 # All reviewed files use nonnested namespace declarations and ordinary comments.
 # Remove genuine nested Lean block comments, line comments; names in this corpus have no quotes.
 buf=[]; i=0;c=0
 while i<len(content):
  if c:
   if content.startswith('/-',i): c+=1;i+=2;continue
   if content.startswith('-/',i): c-=1;i+=2;continue
   if content[i]=='\n': buf.append('\n')
   i+=1;continue
  if content.startswith('/-',i): c+=1;i+=2;buf.append(' ');continue
  if content.startswith('--',i): i=content.find('\n',i);i=len(content) if i<0 else i;continue
  buf.append(content[i]);i+=1
 assert not c
 clean=''.join(buf)
 pattern=r"(?<!\w)(?:sorryAx|admitAx|sorry|admit|axiom|axioms|opaque|unsafe|implemented_by|native_decide|extern|run_tac|run_cmd|initialize|elab|macro|syntax)(?!\w)"
 for ix,line in enumerate(clean.splitlines(),1):
  line=re.sub(r'#print\s+axioms','',line)
  hit=re.search(pattern,line) or re.search(r"^\s*(?:private\s+)?constants?\s+",line)
  if hit: findings.append((f,ix,hit.group()))
 ns=re.findall(r'^namespace\s+([\w.]+)\s*$',clean,re.M)
 assert len(ns)<=1,(f,ns)
 pr=(ns[0]+'.') if ns else ''
 decs=re.findall(r'^\s*(?:@\[[^\]]+\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([\w\u0080-\uffff\x27.]+)',clean,re.M)
 for kind,name in decs: declarations.append((n,kind,pr+name))
assert not findings,findings
assert len(set(x[2] for x in declarations))==len(declarations)
(E/'old-byte-comparison.tsv').write_text('source\tfixed_git_sha256\tfrozen_sha256\n'+''.join('\t'.join(row)+'\n' for row in oldrows))
(E/'all-source-SHA256SUMS').write_text('\n'.join(hashes)+'\n')
(E/'all-declarations.tsv').write_text(''.join('\t'.join(row)+'\n' for row in declarations))
(E/'AllAudited.lean').write_text('\n'.join('import '+n for n in oldnames+newnames)+'\n'+'\n'.join('#print axioms '+name for _,_,name in declarations)+'\n')
json.dump({'archive':z.name,'archive_bytes':z.stat().st_size,'archive_sha256':expected,'source_units':len(hashes),'old_files_identical':len(oldrows),'git':old,'git_origin':run('git','-C',repo,'remote','get-url','origin').decode().strip(),'lean':lv,'mathlib':mhead,'mathlib_pins':dep,'forbidden_source_findings':findings,'all_named':len(declarations),'by_kind':dict(Counter(x[1] for x in declarations)),'new_by_kind':dict(Counter(x[1] for x in declarations if x[0] in newnames))},(E/'source-evidence.json').open('w'),indent=2)
print((E/'source-evidence.json').read_text())
