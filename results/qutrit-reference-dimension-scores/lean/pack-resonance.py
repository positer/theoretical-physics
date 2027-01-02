"""Deterministic source-only complete replay and manifest."""
from pathlib import Path
import hashlib,sys,zipfile
root=Path(__file__).resolve().parent
idx=root/'SHA256SUMS-resonance'
names=sorted([p.relative_to(root).as_posix() for p in root.glob('NTag/*.lean')]+['AuditQutrit.lean','AuditResAll.lean','README.md','RESONANCE.md','SHA256SUMS','check-audit.py','check-resonance.py','checked-declarations.tsv','resonance-declarations.tsv','lean-toolchain','pinned-mathlib-dependencies.json','replay.sh','replay-resonance.sh','verified-fresh.log','fresh-resonance.log','resonance-audit.txt','pack-resonance.py'])
idx.write_text(''.join(f"{hashlib.sha256((root/n).read_bytes()).hexdigest()}  {n}\n" for n in names))
out=root.parent/'N-qutrit-positive-resonance-v1.1-Lean4-complete.zip'
with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for n in sorted(names+[idx.name]):
  info=zipfile.ZipInfo(n,(2027,1,2,0,0,0));info.external_attr=(0o100755 if n.endswith('.sh') else 0o100644)<<16
  z.writestr(info,(root/n).read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
print(out.name,out.stat().st_size,hashlib.sha256(out.read_bytes()).hexdigest())
