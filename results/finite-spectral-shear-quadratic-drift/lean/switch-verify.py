import re,pathlib,json
r=pathlib.Path
names=[n for _,n in json.loads(r('switch-map.json').read_text())]
s=r('SwitchAudit.log').read_text()
pat=r"'(SwitchLC\.\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)"
axioms={n:[x.strip() for x in a.split(',') if x] for n,a in re.findall(pat,s)}
assert set(names)==set(axioms),(set(names)-axioms.keys())
assert all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in axioms.values())
modules=r('modules.txt').read_text().split()+'SwitchModel SwitchLower SwitchClass SwitchLifts SwitchPhysical SwitchVector SwitchBest SwitchAudit'.split()
for m in modules:
 x=r(m+'.log').read_text();assert x.rstrip().endswith('EXIT=0'),m
 if m.startswith('Switch'):assert 'warning:' not in x,m
print(len(modules),'compilation units EXIT0;',len(names),'new declarations audited;', sum(len(re.findall(r'^theorem ',r(m+'.lean').read_text(),re.M)) for m in modules if m.startswith('Switch')), 'new theorems; only standard axioms:',sorted(set().union(*map(set,axioms.values()))))
