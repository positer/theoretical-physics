import pathlib as p,re,sys
base=p.Path(__file__).resolve().parent; decl=[]; thm=0
for q in sorted((base/'FWNext').glob('*.lean')):
 if q.name=='Audit.lean':continue
 src=re.sub(r'/-.*?-/|--[^\n]*','',q.read_text(),flags=re.S)
 if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',src):raise SystemExit('forbidden declaration '+str(q))
 names=re.findall(r'^(theorem|def|structure|abbrev)\s+([^\s(:{]+)',src,re.M)
 decl.extend('FW.Multi.'+v for _,v in names);thm+=sum(k=='theorem' for k,v in names)
audit='import FWNext.Sharp\n'+''.join('#print axioms '+n+'\n' for n in decl)
if len(sys.argv)==1:(base/'FWNext/Audit.lean').write_text(audit);print(len(decl),thm);sys.exit()
assert (base/'FWNext/Audit.lean').read_text()==audit
txt=p.Path(sys.argv[1]).read_text()
obs=re.findall(r"'(FW\.Multi\.[^']+)' (?:depends on axioms:|does not depend on any axioms)",txt)
assert sorted(obs)==sorted(decl),(set(obs)^set(decl))
axs={x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',txt) for x in a.split(',') if x.strip()}
assert axs<={'propext','Classical.choice','Quot.sound'},axs
print(f'extension: {len(decl)} declarations, {thm} theorems; axioms {sorted(axs)}')
