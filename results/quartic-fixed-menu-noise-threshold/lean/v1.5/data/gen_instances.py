import json
from fractions import Fraction as Q
from pathlib import Path
ds=json.loads(Path('interior.json').read_text()); out=Path('build')
def fmt(x):
 q=Q(x);return ('('+str(q.numerator)+'/'+str(q.denominator)+')') if q.denominator!=1 else str(q.numerator)
def vec(xs):
 return '['+',\n  '.join(map(fmt,xs))+']'
for j,r in enumerate(ds):
 ns=len(r['cover']); b='Case'+str(ns); p=out/(b+'.lean');n=ns
 v=r['v']; eps=r['eps']; k=r['k']; l=r['l']; X=r['X'];c=r['cover'];lo=r['Hlo'];p0=r['pack']
 assert all(r['witness_pairs'][w]['u']==r['u_adjacent'][r['witness_pairs'][w]['i']] for w in range(len(r['witness_pairs'])))
 s='''import RationalVerifier
open QStrip.Cert QStrip.RationalCert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace '''+'QCase'+str(n)+'\n'
 for label,xs in [('nodes', [0]+[i[1] if i[1]!='X' else X for i in c]),('parameters',[i[0] for i in c]),('points',p0),('lowers',lo),('witnesses',r['u_adjacent'])]:
  s+='def '+label+' : List ℚ := '+vec(xs)+'\n'
 s+='''def sample : Dataset '''+str(n)+''' := {
  v:='''+fmt(v)+', k:='+fmt(k)+', e:='+fmt(eps)+', left:='+fmt(l)+'''
  nodes:=fun i => nodes.getD i 0
  u:=fun i => parameters.getD i.val 0
  x:=fun i => points.getD i.val 0
  h:=fun i => lowers.getD i.val 0
  wit:=fun i _ => witnesses.getD i.val 0 }
theorem head_cert : Head sample := by decide +kernel
theorem seg_cert : ∀ i, Seg sample i := by decide +kernel
theorem pt_cert : ∀ i, Pt sample i := by decide +kernel
theorem pair_cert : ∀ i j, i<j → Pair sample i j := by decide +kernel
theorem exact_count : Exact ('''+fmt(v)+''' : ℝ) '''+str(n)+''' := by
  have h := exact_of_checks (by decide : 0<'''+str(n)+''') sample head_cert seg_cert pt_cert pair_cert
  change Exact ((('''+fmt(v)+''' : ℚ) : ℝ)) '''+str(n)+''' at h
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h
#print axioms exact_count
end QCase'''+str(n)+'\n'
 p.write_text(s)
