from pathlib import Path
import re, json
mods='PhaseLC FiniteDevice TwirlRoot TwirlModel TwirlStates SignedLC Readback Endpoint ClockOrigins ClockEndpoint ClockGauge ClockGaugeRaw PulseRaw PulseDecode PulseGauge PulseWitness PulseNoise PulseNoiseEndpoint PulseUpper QuadRaw QuadNoise QuadAlias QuadGauge QuadMatrix QuadEndpoint QuadNearest'.split()
p=Path('.')
new=mods[19:]
theorems=[]; names={}
for m in new:
 s=(p/(m+'.lean')).read_text()
 th=re.findall(r'^theorem\s+(\w+)',s,re.M); names[m]=th; theorems+=th
(p/'QuadAudit.lean').write_text('import QuadNearest\nimport QuadEndpoint\nimport QuadGauge\n'+'\n'.join('#print axioms QuadLC.'+n for n in theorems)+'\n'+'\n'.join('#check QuadLC.'+n for n in ['affine_h','five_frame_h','chosen_alias','raw_modular_gauge','data_nearest'])+'\n')
(p/'modules.txt').write_text(' '.join(mods+['QuadAudit'])+'\n')
(p/'new-theorems.json').write_text(json.dumps(names,indent=2)+'\n')
