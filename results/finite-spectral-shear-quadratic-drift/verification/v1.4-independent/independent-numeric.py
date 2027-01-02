#!/usr/bin/env python3
"""Independent exact integer and small physical spot checks, from printed certificates.
Use the pre-DFT pair/energy formula on 40 labels; no LEAN or optimizer dependency."""
from cmath import exp
from math import pi,cos,sin
from fractions import Fraction as F
from itertools import product,combinations
import json
cis=lambda s:exp(1j*s)
P=[(-28,25,-2,-20,20,-4,24,9,4),(-4,7,1,4,2,-1,-9,9,4),(-2,0,1,-2,0,0,4,3,2),(-8,5,2,-8,0,0,0,9,8),(-3,0,2,3,-9,3,-12,4,3),(-11,0,2,-5,0,0,10,4,5),(-4,-3,2,4,-8,2,-2,3,4),(-12,-1,6,-12,32,-8,-32,17,12),(-16,-135,52,40,-60,10,90,59,40),(3,-16,6,3,-9,3,-18,4,3)]
z=(0,0,0,0,0); a=(-3,8,-6,0,1); b=(-1,0,6,-8,3)
D=[(a,tuple(-x for x in a),16),(a,tuple(-x for x in a),16),((-1,2,0,-2,1),z,4),(a,z,16),((-1,3,-3,1,0),z,6),((0,-1,3,-3,1),z,10),(b,z,24),(b,(0,2,-6,6,-2),24),((0,-8,24,-24,8),(3,0,-18,24,-9),80),((1,-3,3,-1,0),z,6)]
expected=list(map(F,['9/4','9/4','3/2','9/8','4/3','4/5','3/4','17/12','59/40','4/3']))
T=.499; g=1.27; v=.96; boost=3
modes=[(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1),(-2,0)]
axes=[(1,0),(0,1)]; controls=[(0,0)]+axes
def poly(a,j):return a[0]+j*a[1]+j*j*a[2]
def carrier(i,j,m,p):
 return cis(-j*T*g-2*T*boost*j*p[j]*g*sum(x*y for x,y in zip(i,m)))
def dev(p,y,src,ref,act):
 u=(y/(2*T*boost),)*2; h=tuple(x/g for x in u)
 # A single static state prepared once. Evaluate both off-diagonal orientations,
 # including angular sampling and known absolute gain. Diagonals contributed below.
 coh={(m,l,k):sum(cis(l*src[j]+2*pi*j*k/5) for j in range(5))/5
  for m,l,k in product(axes,(-1,1),range(5))}
 assert max(map(abs,coh.values()))<=1+2e-14
 rt={}
 for j,i in product(range(5),controls):
  c=[p[j]*boost*x for x in i]; gam=j*T*u[0]-(ref[j] if i==(0,0) else act[j])
  pre={(m,f):int(m==(0,0))+0j for m,f in product(modes,range(3))}
  for (m,l,k),co in coh.items():
   xE=2*pi*k/(5*T)+g*sum((c[t]+m[t]-l*h[t]/2)**2 for t in range(2))
   zE=g*sum((c[t]+l*h[t]/2)**2 for t in range(2))
   for f in range(3):
    s=co/40*cis(-j*T*(xE-zE)-l*(2*pi*f/3+gam))
    pre[m,f]+=s;pre[tuple(-x for x in m),f]+=s.conjugate()
  for m,L in product(modes,(-1,0,1)):
   rt[i,j,m,L]=40*v/3*sum(cis(L*f*2*pi/3)*pre[m,f] for f in range(3))
 return rt
def observed(p,z,alpha):
 Y={}
 for i,j,m,L in product(controls,range(5),modes,(-1,0,1)):
  if m==(0,0) and L==0: term=40*v
  elif (m in axes or tuple(-x for x in m) in axes) and L:
   neg=m not in axes
   M=tuple(-x for x in m) if neg else m; l=-L if neg else L
   term=v*carrier(i,j,M,p)*cos(alpha)*(z[j]**l if i!=(0,0) else 1)
   if neg:term=term.conjugate()
  else:term=0
  Y[i,j,m,L]=term
 return Y
def check(Y,rt,alpha):
 return max(abs(a-rt[k])-v*sin(alpha) for k,a in Y.items())
def code(i):
 return tuple(1 if j<=(1 if i==0 else 2) else -1 for j in range(5))
out=[];mx=-999; tests=0
for ix,((a,b,c,A,B,C,H,Y,n),(U,V,L),want) in enumerate(zip(P,D,expected)):
 m=ix%5; p=code(ix//5); d=[j*p[j] for j in range(5)]
 assert all(sum(w[j]*j**q for j in range(5))==0 for w,q in product((U,V),range(3)))
 assert U[m]+V[m]==0 and sum(w*x for w,x in zip(U,d))==L and L>0 and L%2==0
 assert F(sum(map(abs,U))+sum(map(abs,V)),L)==F(Y,n)==want
 for j in range(5):
  t=H*(j==m)
  assert abs(t+poly((A,B,C),j))<=n and abs(t+poly((a,b,c),j)+d[j]*Y)<=n
 alpha=.007
 mid=observed(p,[1]*5,alpha)
 for sign in (-1,1):
  sc=sign*alpha/n;rt=dev(p,sc*Y,[sc*H*(j==m) for j in range(5)],
   [sc*poly((A,B,C),j) for j in range(5)],[sc*poly((a,b,c),j) for j in range(5)])
  mx=max(mx,check(mid,rt,alpha));tests+=len(mid)
 out.append(str(want))
def interp(nodes,ys,j):
 return sum(ys[x]*prod([(j-k)/(x-k) for k in nodes if k!=x]) for x in nodes)
def prod(xs):
 r=1
 for x in xs:r*=x
 return r
alpha=.8;p=(1,-1,-1,1,-1);y=1.2;P0=(-.91,.33,-.51); E=[.1,-.2,.4,-.4,1.25]
z0=[cis(poly(P0,j)+j*p[j]*y+E[j]) for j in range(5)]; obs=observed(p,z0,alpha)
for s in range(4):
 for nodes in combinations(range(5),s):
  for dy in (0,.017):
   y1=y+dy;P1=(P0[0]+dy,P0[1]+2*dy,P0[2]-dy)
   errs=[poly(P0,j)-poly(P1,j)-j*p[j]*dy+E[j] for j in range(5)]
   assert max(map(abs,errs))<=2*alpha
   B=[x/2 for x in errs];Q=[interp(nodes,B,j) for j in range(5)]
   assert all(abs(B[j]-Q[j])<1e-12 for j in nodes)
   rt=dev(p,y1,[B[j]-Q[j] for j in range(5)],Q,[Q[j]+poly(P1,j) for j in range(5)])
   mx=max(mx,check(obs,rt,alpha));tests+=len(obs)
assert mx<1e-10
print(json.dumps({'exact_rows':out,'all_product_disk_coordinate_checks':tests,'masks_card_le_3_checked':26,
 'worlds_per_section':2,'primal_lower_worlds':20,'maximum_disk_excess_floating':mx,
 'physical_method':'separate energies at each endpoint; all three pre-DFT angles and explicit post-DFT; 7 spatial modes incl DC and dark (all remaining modes formally dark). Numeric cross-check, not proof.'},indent=2))
