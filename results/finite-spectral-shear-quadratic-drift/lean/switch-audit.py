import pathlib,re,json
files='SwitchModel SwitchLower SwitchClass SwitchLifts SwitchPhysical SwitchVector SwitchBest'.split()
rows=[]
for f in files:
 s=pathlib.Path(f+'.lean').read_text()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s)
 for n in re.findall(r'^(?:theorem|def|abbrev) (\w+)',s,re.M):rows.append((f,'SwitchLC.'+n))
pathlib.Path('SwitchAudit.lean').write_text('import SwitchBest\nimport SwitchVector\nimport SwitchLifts\n'+'\n'.join('#print axioms '+n for _,n in rows)+'\n'+'\n'.join('#check SwitchLC.'+n for n in ['minimax','jump_lower','classify','full_choice','first_switch','second_switch','physical_details','physical_inverse'])+'\n')
pathlib.Path('switch-map.json').write_text(json.dumps(rows,indent=1)+'\n')
