"""Validate the published Lean source and clean application build. No package code is imported.
Usage: python3 validate-public-replay.py path/to/lean path/to/complete/build path/to/replay.log
Public adaptation of the independent freeze-to-build validator; the original audit compared the two private frozen archives as well.
"""
import sys,pathlib,hashlib,re,csv,collections
from io import StringIO
from pathlib import Path
L,B,R=map(Path,sys.argv[1:])
H=lambda b:hashlib.sha256(b).hexdigest()
raw={p.relative_to(L).as_posix():p.read_bytes() for p in L.rglob('*') if p.is_file()}
manifest={name:d for d,name in (l.split('  ',1) for l in raw['SOURCE-SHA256'].decode().splitlines())}
assert all(H(raw[n])==d for n,d in manifest.items())
assert H(raw['src/PhaseMain.lean'])=='b422e0b127ee4aafe04a0914cbf2667e6f7af7660c379713b15425e399d91ad7'
len0=0
for prefix,aud,nd,nt in [('legacy/','AuditComplete',237,138),('src/','PhaseAudit',92,66)]:
   decl=set();kind=collections.Counter()
   for name,data in raw.items():
       if not name.startswith(prefix) or not name.endswith('.lean'): continue
       f=Path(name).name
       assert (B/f).read_bytes()==data
       len0+=1
       st=re.sub(r'/-.*?-/|--[^\n]*','',data.decode(),flags=re.S)
       assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|opaque|unsafe|implemented_by|extern|run_tac|run_cmd|elab_rules|macro_rules)\b',st),f
       ns=[]
       for ln in st.splitlines():
         line=ln.strip()
         if line.startswith('namespace '):ns.append(line.split()[1])
         elif line.startswith('end ') and ns: ns.pop()
         m=re.match(r'^(?:noncomputable\s+|private\s+|protected\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance|axiom|opaque|constant)\s+([^\s(:{]+)',line)
         if m:
             n='.'.join(ns+[m[2]]);assert n not in decl;decl.add(n);kind[m[1]]+=1
   prog=raw[prefix+aud+'.lean'].decode(); expected=re.findall(r'^#print axioms (\S+)\s*$',prog,flags=re.M)
   assert len(expected)==len(set(expected))==nd==len(decl) and set(expected)==decl
   assert kind['theorem']==nt
   if prefix=='src/':
       tab=list(csv.DictReader(StringIO(raw['evidence/declarations.tsv'].decode()),delimiter='\t'))
       assert [r['qualified_name'] for r in tab]==expected and len(tab)==nd
   lr=(B/(aud+'.replay.log')).read_bytes()
   prior=raw['evidence/'+('legacy237-audit.log' if prefix=='legacy/' else 'module-logs/PhaseAudit.replay.log')]
   assert prior==lr
   ax=collections.Counter()
   lines=lr.decode().splitlines()
   assert len(lines)==nd
   allowed={'propext','Classical.choice','Quot.sound'}
   for line,n in zip(lines,expected):
       m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
       assert m and m[1]==n,(line,n)
       used=set(m[2].split(', ')) if m[2] else set()
       assert used<=allowed
       ax.update(used)
   print(aud,dict(kind),'= ',nd,'audited; axiom occurrences',dict(ax),'sha',H(lr))
mrows=re.findall(r'^(\w+) (\d+)$',R.read_text(),re.M)
assert len(mrows)==len0==38 and all(e=='0' for n,e in mrows)
assert len(list(B.glob('*.olean')))==38
print('Compiled 38 source files in a fresh project build (21+1 old and 15+1 new); zero module failure. No unchecked body or custom axiom.')
print('Published Lean source manifest SHA-256',H(raw['SOURCE-SHA256']))
print('Core sha',H(raw['src/PhaseMain.lean']))
print('Replay-log sha',H(R.read_bytes()))
