"""Verify full explicit-declaration axiom output; sources do not use native_decide."""
from pathlib import Path
import re, sys
root=Path(__file__).resolve().parent
expected=[]
for f in sorted((root/'FW').glob('*.lean')):
 if f.stem=='Audit':continue
 s=f.read_text()
 if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', re.sub(r'/-(?:.|\n)*?-/|--[^\n]*','',s)):raise SystemExit('unverified construct: '+str(f))
 expected += ['FW.'+x for x in re.findall(r'^(?:theorem|def|structure)\s+([^\s(:{]+)',s,re.M)]
if len(sys.argv)==1:
 (root/'FW/Audit.lean').write_text('import FW.Core\n'+''.join('#print axioms '+n+'\n' for n in expected));print(len(expected));sys.exit()
out=Path(sys.argv[1]).read_text()
names=re.findall(r"'(FW\.[^']+)' (?:depends on axioms:|does not depend on any axioms)",out)
if set(names)!=set(expected):raise SystemExit('missing/unexpected: '+str(set(names)^set(expected)))
sets=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out)
used={x.strip() for s in sets for x in s.split(',') if x.strip()}
if not used<={'propext','Classical.choice','Quot.sound'}:raise SystemExit(str(used))
print(f'{len(names)} explicit declarations checked; axioms: {sorted(used)}')
