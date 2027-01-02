from pathlib import Path
import re,csv,sys
root=Path(__file__).resolve().parent
log=Path(sys.argv[1]).read_text()
assert log.splitlines()[-1]=='EXIT 0' and 'error:' not in log and 'error(' not in log and 'sorryAx' not in log
passed=[s[5:] for s in log.splitlines() if s.startswith('PASS ')]
assert len(passed)==len(set(passed))==47,passed
assert set(passed)=={'NTag.'+x.stem for x in root.glob('NTag/*.lean')}|{'AuditQutrit','AuditResAll','AuditCohAll'}
allowed={'propext','Classical.choice','Quot.sound'}
for filename in ['checked-declarations.tsv','resonance-declarations.tsv','coherent-declarations.tsv']:
 rows=list(csv.DictReader((root/filename).open(),delimiter='\t'));total=set()
 for row in rows:
  hit=re.search("'"+re.escape(row['name'])+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
  assert hit, row['name']
  deps=set(filter(None,(hit[1] or '').split(', ')))
  assert deps<=allowed, (row['name'],deps-allowed)
  total |= deps
 print(f'{filename}: {len(rows)} declarations, {sum(x["kind"]=="theorem" for x in rows)} public theorems; dependency union: {sorted(total)}')
for p in [*root.glob('NTag/*.lean'),root/'AuditQutrit.lean',root/'AuditResAll.lean',root/'AuditCohAll.lean']:
 assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|sorryAx)\b',p.read_text()),p
old=len(re.findall(r'^NTag/(?!NRes).*?: warning:',log,re.M))
new=len(re.findall(r'^NTag/NRes.*?: warning:',log,re.M))
assert new==0,new
print(f'PASS: 47/47 kernel compile units; original unchanged v1.0 linter warnings {old}, v1.1 addendum warnings {new}, v1.2 ancillary lints counted separately.')
