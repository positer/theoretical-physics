"""Certificate for the illustration in the note. No imports beyond stdlib."""
from fractions import Fraction as F
from itertools import pairwise
def conj(z): return z[0],-z[1]
def mul(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def det(x,y,z): return 1+2*x*y*z-x*x-y*y-z*z
r=F(1,3); q=F(99,101),F(20,101); phase=[(F(1),F(0)),q,conj(q)]
sqrtlo,sqrthi=F(17320508,10**7),F(17320509,10**7)
assert sqrtlo**2<3<sqrthi**2
p=[]
for t in (F(1,100),F(1,50)):
 d=1+t*t;x=-r*(1-t*t)/d;y=2*r*t/d
 assert x*x+y*y==r*r and y*(3*x*x-y*y)>0
 for sign in (-1,1):
  v=[]
  for a,b in pairwise(phase+[phase[0]]):
   u,w=mul(conj(a),b)
   v.append(x/u+sign*y/w)
  assert 1-v[0]**2>F(83,100) and all(1-xi*xi>0 for xi in v) and det(*v)>F(45,100)
 # Sorted cyclic eigenvalues: a=1+2x, b=1-x-sqrt(3)y, c=1-x+sqrt(3)y.
 a=1+2*x; blo,bhi=1-x-sqrthi*y,1-x-sqrtlo*y; clo=1-x+sqrtlo*y
 assert 0<a<blo<bhi<clo and 3*a*bhi<2*a*a+blo*clo
 prob2=(a*blo,a*bhi); prob3=1-3*r*r+2*x*(x*x-3*y*y)
 print(str(t),"P2 lies in",tuple(map(float,prob2)),"P3 =",prob3)
 p.append((prob2,prob3))
assert p[0][0][0]>p[1][0][1] and p[0][1]<p[1][1]
print("PASS exact strict operational reversal using the proved formulas")
