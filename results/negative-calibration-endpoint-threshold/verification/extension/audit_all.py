from pathlib import Path
import sys,re,json
mods='Product Actual Words Triple Oracle Small Exact Coverage Det CalLaw CalRule AllNP AllBridge AllCross AllMinimax AllGatesBase AllUnique AllGates AllFirst'.split()
names={}
for i,m in enumerate(mods):
 s=Path(m+'.lean').read_text()
 assert not re.search(r'^\s*(axiom|unsafe|opaque)\s|\b(sorry|admit|native_decide)\b',re.sub(r'(?s)/-.*?-/|(?m:--[^\n]*)','',s)),m
 for kind,n in re.findall(r'^(?:@\[.*?\]\s*)?(?:(?:noncomputable|protected)\s+)?(theorem|lemma|def|abbrev)\s+(\w+)',s,re.M):
  ns='M0031' if i<2 else 'UniformTag' if i<9 else 'CalLaw' if i<11 else 'AllCal'
  names[ns+'.'+n]=dict(module=m,kind=kind,new=i>=11)
if '--check' not in sys.argv:
 Path('AllAudit.lean').write_text('import AllFirst\n'+'\n'.join('#print axioms '+k for k in names)+'\n')
else:
 log=Path('AllAudit.log').read_text()
 per=dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log))
 per.update({x:'' for x in re.findall(r"'([^']+)' does not depend on any axioms",log)})
 assert set(per)==set(names),(set(names)-set(per),set(per)-set(names))
 for k,s in per.items():
  a=sorted(x.strip() for x in s.split(',') if x.strip())
  assert set(a)<={'propext','Classical.choice','Quot.sound'},(k,a)
  names[k]['axioms']=a
 Path('all-axioms.json').write_text(json.dumps(names,indent=2)+'\n')
 x=[v for v in names.values() if v['new']]
 print('Audited',len(names),'New',len(x),'New theorems',sum(v['kind'] in ('theorem','lemma') for v in x),'New modules',len(mods)-11,'Total math modules',len(mods))
 print('actual_all_m',names['AllCal.actual_all_m']['axioms'])
 print('actual_gate',names['AllCal.actual_gate']['axioms'])
 print('first_formula',names['AllCal.first_formula']['axioms'])
 print('balance_unique',names['AllCal.balance_unique']['axioms'])
