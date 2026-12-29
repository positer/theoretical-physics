"""Audit all exported theorem dependencies in the observed compiler logs (Python 3)."""
from pathlib import Path
import re, hashlib, sys
root=Path(__file__).resolve().parent
modules='Packet TorusBridge RealMetric BoxReadout BoxIndex Rectangle Translated Measured ExactMoment FourModes Direct Witness CutModel CutWitness Decode OpBound Sqrt Stability Boundary SafeRead'.split()
allowed={'propext','Classical.choice','Quot.sound'}
src_decls=0; audit=0
for m in modules:
    s=(root/(m+'.lean')).read_text(); l=(root/(m+'.log')).read_text()
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by|native_decide)\b',s):
        raise ValueError('forbidden placeholder/declaration or native escape: '+m)
    # All declaration proofs in these source files have explicit #print axioms entries.
    decls=re.findall(r'^theorem\s+([^\s{(:]+)',s,re.M)
    prts=re.findall(r'^#print axioms\s+(\S+)',s,re.M)
    if set(decls)!=set(prts) or len(decls)!=len(prts):
        raise ValueError('missing declaration audit '+m+':'+str(set(decls)^set(prts)))
    seen=[]
    for line in l.splitlines():
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
        free=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
        if free:
            seen.append(free[1].split('.')[-1]);continue
        if not match: raise ValueError('unexpected log line: '+line)
        seen.append(match[1].split('.')[-1])
        if set(x.strip() for x in match[2].split(',') if x.strip())-allowed:
            raise ValueError('nonstandard dependency: '+line)
    if sorted(seen)!=sorted(decls): raise ValueError('source/log declaration mismatch: '+m)
    src_decls+=len(decls);audit+=len(seen)
    print(f'{m:16s} {len(decls):3d} compiler audits matched; SHA256={hashlib.sha256(s.encode()).hexdigest()}')
full=(root/'clean-build.log').read_text()
if re.findall(r'^EXIT0:(\w+)$',full,re.M)!=modules: raise ValueError('failed or incomplete build')
print(f'CLEAN PASS: {len(modules)} distinct modules, {src_decls} source theorems and {audit} compiler axiom audits; only standard dependencies.')

