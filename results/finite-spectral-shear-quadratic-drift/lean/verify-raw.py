from pathlib import Path
import hashlib, json, re
p = Path('.')
mods = (p/'all-modules.txt').read_text().split()
assert len(mods)==48==len(set(mods))
assert {f.stem for f in p.glob('*.lean')}==set(mods)
old=(p/'frozen-35-SHA256SUMS').read_text().splitlines()
assert len(old)==35
oldmods=[]
for row in old:
 h,n=row.split(maxsplit=1)
 assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h,n
 oldmods.append(Path(n).stem)
assert set(oldmods)==set(mods[:35])
for m in mods:
 s=(p/(m+'.lean')).read_text()
 assert not re.search(r'^\s*(axiom|unsafe|opaque|sorry|admit|native_decide)\b|\bby\s+(sorry|admit|native_decide)\b|\bsorryAx\b',s,re.M),m
 t=(p/(m+'.log')).read_text()
 assert t.rstrip().endswith('EXIT=0') and 'error:' not in t and "declaration uses 'sorry'" not in t,m
names=[]
new_theorems=0
for m in mods[35:]:
 if m=='RawAudit': continue
 s=(p/(m+'.lean')).read_text()
 matches=re.findall(r'^(theorem|def|abbrev|inductive|structure)\s+(\w+)',s,re.M)
 names.extend('RawSection.'+n for _,n in matches)
 new_theorems+=sum(t=='theorem' for t,_ in matches)
assert len(names)==87==len(set(names))
assert new_theorems==37
logged=(p/'RawAudit.log').read_text()
pat=r"'(RawSection\.\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)"
axioms={n:[x.strip() for x in a.split(',') if x] for n,a in re.findall(pat,logged)}
assert set(axioms)==set(names),(set(names)-set(axioms),set(axioms)-set(names))
assert all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in axioms.values())
print(json.dumps({'total_units':len(mods),'frozen_source_units':len(old),'new_proof_units':12,'new_audit_units':1,'new_theorems':new_theorems,'new_declarations':len(names),'axiom_union':sorted(set().union(*map(set,axioms.values()))),'raw_audit':'PASS'},indent=2))
