"""Secondary independent standard-library small-case enumeration. Not used by Lean."""
from fractions import Fraction as F
from itertools import product
from math import prod
from collections import Counter
P=[F(x,48) for x in (27,9,9,3)]
Q=[F(x,48) for x in (28,8,8,4)]
W=list(product(range(8),repeat=3))
hit=lambda w:all(i>=4 for i in w) and w.count(7)==1 and all(i in (5,6,7) for i in w)
def atoms(s,l):
 return [(1-(1+l)/3)/4]*4+[(x+l/4)/3 for x in s]
def diffs(l):
 a,b=atoms(P,l),atoms(Q,l)
 assert sum(a)==sum(b)==1
 return [prod(a[i] for i in w)-prod(b[i] for i in w) for w in W]
g=lambda p:576*p*p+168*p-13
A=-g(F(1,1000))/248832; B=F(31,248832)
policy=[x>0 for x in diffs(F(0))]
assert len(W)==512 and sum(hit(w) for w in W)==12
for l in (F(0),F(1,500),F(1,11),F(1,8),F(1,3)):
 d=diffs(l); assert sum(d)==0
 assert sum(v for v,w in zip(d,W) if hit(w))==g(l/2)/248832
 assert all(v==0 or (v>0)==dec or hit(w) for v,dec,w in zip(d,policy,W))
 for m in (0,1,7,8):
  u=F(5,6)**m;q0=31*u/(13+31*u)
  cc=Counter(k.count(1) for k in product((0,1),repeat=m))
  sec=lambda k:(l/2)**k*(1-l/2)**(m-k)
  assert sum(v*sec(k) for k,v in cc.items())==1
  cond={k:sum(dv*(1 if k>0 else q0) if hit(w) else dv*dec for dv,w,dec in zip(d,W,policy)) for k in cc}
  tv=sum(abs(v) for v in d)/2
  reg=tv-sum(v*sec(k)*cond[k] for k,v in cc.items())
  q=1-(1-q0)*(1-l/2)**m; pred=(max(g(l/2),0)-g(l/2)*q)/248832
  assert reg==pred
  if m<=7: assert reg<=13*q0/248832
for m in (7,8,9,25,70):
 u=F(5,6)**m;D=(F(5,6)/F(999,1000))**m
 L=A*B*D/(A+B*D);K=13*31*u/((13+31*u)*248832)
 assert (L>K)==(m>=8)
 print('m=%d K=%.15g L=%.15g L-K=%.15g'%(m,K,L,L-K))
print('OK independent 512-word rational checks for five parameter values; m=0,1,7,8. Not the exhaustive Lean proof.')
