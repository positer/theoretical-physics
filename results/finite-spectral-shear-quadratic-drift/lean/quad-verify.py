from pathlib import Path
import json,re
p=Path('.'); modules=(p/'modules.txt').read_text().split(); names=json.loads((p/'new-theorems.json').read_text())
T=sum(map(len,names.values())); ax=set()
for m in modules:
 s=(p/(m+'.lean')).read_text()
 assert not re.search(r'^\s*(axiom|unsafe|opaque|sorry|admit|native_decide)\b|\bby\s+(sorry|admit|native_decide)\b',s,re.M),m
 t=(p/(m+'.log')).read_text(); assert t.rstrip().endswith('EXIT=0') and 'error:' not in t and 'declaration uses \'sorry\'' not in t,m
L=(p/'QuadAudit.log').read_text()
for name in sum(names.values(),[]):
 assert "'QuadLC."+name+"' " in L,name
for block in re.findall('depends on axioms: \\[(.*?)\\]',L,re.S):
 ax.update(x.strip() for x in block.split(','))
assert ax <= {'propext','Classical.choice','Quot.sound'},ax
print('total compilation units (including audit):',len(modules))
print('new substantive modules:',len(names))
print('new named kernel-checked theorems:',T)
print('union of axioms:',sorted(ax))
for m,theorems in names.items(): print(m,len(theorems))
print('all source/exit/axiom checks passed')
