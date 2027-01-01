from pathlib import Path
import csv,re,sys
root=Path(__file__).resolve().parent
log=Path(sys.argv[1]).read_text()
rows=list(csv.DictReader((root/'checked-declarations.tsv').open(),delimiter='\t'))
allowed={'propext','Classical.choice','Quot.sound'}
actual=set()
for row in rows:
 name=row['name']
 hit=re.search("'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
 assert hit,name
 deps=set(filter(None,(hit[1] or '').split(', ')))
 assert deps<=allowed,(name,deps-allowed)
 actual|=deps
assert 'error:' not in log and 'sorryAx' not in log and 'EXIT 0' in log
assert sum(l.startswith('PASS ') for l in log.splitlines())==15
for p in [*(root/'NTag').glob('*.lean'),root/'AuditQutrit.lean']:
 assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|sorryAx)\b',p.read_text()),p
print(f'PASS: {len(rows)} checked declarations ({sum(row["kind"]=="theorem" for row in rows)} public theorems); kernel foundations: {sorted(actual)}.')
