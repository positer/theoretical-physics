"""Independent exact scalar and affine feasibility checks of the single target. No package code imported."""
from fractions import Fraction as F
from math import comb
from itertools import combinations,product
def mul(p,q):
 z=[F(0)]*(len(p)+len(q)-1)
 for i,x in enumerate(p):
  for j,y in enumerate(q): z[i+j]+=x*y
 return z
def square(p):return mul(p,p)
def plus(p,q,k=1):return [(p[i] if i<len(p) else 0)+k*(q[i] if i<len(q) else 0) for i in range(max(map(len,(p,q))))]
v=F(253,1000); a=F(3,4); b=F(15,8)
def T(u): return u*(1+u*u)/2
def D(u): return 1/((1-u*u)*(1-u**4))
def slope(u): return 4*u/((1-u*u)*(1-u**4)**2)
def line(u,t): return D(u)+slope(u)*(t-T(u))
def chord(t,d): return d/16/(b-t-d)/(b-t+d)
h=a-T(v); r=chord(T(v),h); e=h*D(v)
assert e == F(87914694500000000,133165157503793247) and r == F(1230805723,84809006028)
pts=[-F(3,100),F(1046,10000),F(13076,100000),T(v)]
for l,z,u in zip(pts,pts[1:],[F(4,25),F(6,25),v]):
 # Expand on x=(t-l)/(z-l) in ordinary power basis, no interpolation.
 y=[line(u,l),slope(u)*(z-l)]
 assert min(y[0],sum(y))>0
 p=mul(square([b-l,l-z]),square(y)); p[0]-=e*e
 p=plus([16*r*c for c in p],y,-e)
 bern=[sum(p[j]*F(comb(k,j),comb(4,j)) for j in range(k+1)) for k in range(5)]
 print('Bernstein signs', [(t>0)-(t<0) for t in bern])
 assert all(t>0 for t in bern[:4]) and (bern[-1]==0 if z==pts[-1] else bern[-1]>0)
for t in (-a,pts[0],pts[-1],a): assert chord(t,a-abs(t))<=r
l=-F(181,6250); z=F(127,1000); wz=F(9,40); top=F(2,5); loY=e/(a+l); hiY=line(v,z)+F(1,200000)
for t,d in ((l,a+l),(z,e/hiY)):
 assert 0<d<=a-abs(t) and d*abs(line(v,t))<=e and chord(t,d)>r
# Constraints are placed on f(t)=c+m*t, not on polynomial coefficients.
# Algorithmic independent elimination by checking every vertex of a CLOSED bounded
# polygon, i.e. strengthening the conclusion to rule out even non-strict residual constraints.
for s1,s2 in product((-1,1),repeat=2):
 planes=[(F(s),s*T(u),D(u)) for u in [F(0),wz,top] for s in (-1,1)]
 planes.extend([(-s1,-s1*l,-loY),(-s2,-s2*z,-hiY)])
 vertices=[]
 for (A,B,C),(D0,E,G) in combinations(planes,2):
  det=A*E-B*D0
  if not det:continue
  c,m=(C*E-B*G)/det,(A*G-C*D0)/det
  if all(alpha*c+beta*m<=gamma for alpha,beta,gamma in planes): vertices.append((c,m))
 assert not vertices
 print('closed bounded intersection, signed case',s1,s2,'empty')
assert (loY*(z-T(wz))+hiY*(T(wz)-l))/(z-l)-D(wz)>F(1,20000)
assert (loY+hiY)/(z-l)-(D(top)+1)/T(top)>3
print('PASS',e,r)
