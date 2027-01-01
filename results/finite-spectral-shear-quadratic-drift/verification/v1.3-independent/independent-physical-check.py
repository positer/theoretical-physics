"""Finite independent sign/scale check. Direct angular sums vs manuscript vs section;
not a substitute for the universal formal proof (finite floating-point witnesses)."""
import cmath,math,random,itertools,json
from pathlib import Path
R=random.Random(202701011403)
cis=lambda t:cmath.exp(1j*t); cos=math.cos; sin=math.sin; pi=math.pi
dot=lambda a,b:sum(x*y for x,y in zip(a,b)); sub=lambda a,b:tuple(x-y for x,y in zip(a,b)); scale=lambda a,b:tuple(a*x for x in b)
p0=(0,0); a1=(1,0); a2=(0,1); signs=(-1,1); axes=(a1,a2); controls=(p0,a1,a2); lset=(-1,0,1); modes=list(itertools.product(range(-2,3),repeat=2))
def factor(z,g,T,b,v,h,c,p,j,m,l,o,gamma,src):
 if m==p0 and l==0: return 40*v
 if m not in axes:
  if scale(-1,m) in axes: return factor(z,g,T,b,v,h,c,p,j,scale(-1,m),-l,o,gamma,src).conjugate()
  return 0j
 if l==0: return 0j
 B=cis(-j*T*g-2*T*b*j*p*g*dot(c,m))
 s=sum(src[m,l,k]*cis(-2*pi*j*k/5) for k in range(5))
 u=scale(g,h)
 return v*B*s*cis(j*T*l*dot(m,u)+dot(m,o)-l*gamma+2*T*b*j*p*l*dot(c,u))
def full(g,T,b,v,h,c,p,j,o,gamma,src):
 c_=scale(b*p,c)
 def E(q,n,r):
  a=tuple(q[i]+c_[i]+(0.5-n)*h[i] for i in range(2))
  return r+g*dot(a,a)
 raw={}
 for m,l,k in itertools.product(axes,signs,range(5)):
  x=m,(1+l)//2,2*pi*k/(5*T); z=p0,(1-l)//2,0.; s=src[m,l,k]
  for fr,to,w in [(x,x,1),(z,z,1),(x,z,s),(z,x,s.conjugate())]:
   M=sub(fr[0],to[0]); gap=E(*fr)-E(*to); dn=to[1]-fr[1]
   for a in range(3):
    bet=2*pi*a/3
    key=(M,a); raw[key]=raw.get(key,0j)+w/40*cis(-j*T*gap+dot(M,o)+dn*(bet+gamma))
 return {(M,L):40*v/3*sum(cis(L*2*pi*a/3)*raw.get((M,a),0j) for a in range(3)) for M,L in itertools.product(modes,lset)}
out=[]
for cD,α in [(0,0),(.016,.086),(.094,.094),(.51,.09),(1.2,.73)]:
 g,T,b,v=.71,.39,3,.84; η=v*sin(α); t=min(cD,α); rr=t+α
 eps=[(-1)**j*rr*(1 if j>0 else 0) for j in range(5)]
 B=[e*t/rr if rr else 0 for e in eps]
 src={(m,l,k):sum(cis(l*B[j]+2*pi*j*k/5) for j in range(5))/5 for m,l,k in itertools.product(axes,signs,range(5))}
 sched=[1,1,1,-1,-1]; y=.46; h=(y/(2*T*b*g),)*2
 # all 25 spatial modes incl all the true bright/DC locations; sample 20 other dark.
 ma=md=mf=0; total=0
 for j,p in enumerate(sched):
  P=-.31+.51*j-.06*j*j; z=cis(P+j*p*y+eps[j])
  for c in controls:
   gamma=j*T*g*h[0]-(P if c!=p0 else 0); o=(0,0)
   actual=full(g,T,b,v,h,c,p,j,o,gamma,src)
   for (m,l),val in actual.items():
    analytic=factor(z,g,T,b,v,h,c,p,j,m,l,o,gamma,src)
    def section(m,l):
     if m==p0 and l==0: return 40*v
     if m not in axes:
      if scale(-1,m) in axes: return section(scale(-1,m),-l).conjugate()
      return 0j
     if l==0:return 0j
     carrier=cis(-j*T*g-2*T*b*j*p*g*dot(c,m))
     return v*carrier*(cos(t) if c==p0 else cos(α)*z**l)
    obs=section(m,l); ma=max(ma,abs(val-analytic)); md=max(md,abs(val-obs)); total+=1
 assert ma<1e-11 and md<=η+1e-11
 out.append(dict(delta=cD,alpha=α,eta=η,coordinate_checks=total,peak_direct_vs_factor=ma,peak_direct_vs_section=md,max_static_coherence=max(map(abs,src.values()))))
print(json.dumps(out,indent=2))

