"""Numeric cross-check only. The analytic proof is separate."""
import numpy as np
from scipy.optimize import brentq
from itertools import product
from math import pi, sqrt
import json
N=5; I=np.arange(N); B=np.exp(2j*pi*np.outer(I,I)/N)/N
p=(sqrt(5)-1)/2; phi=1+p
lam=np.array([2,p,-phi]); weights=np.array([1,2,2])
K=np.array([0,1,2*(1+sqrt(5))/5,(3+2*sqrt(5))/5,8/5,1])
tlist=[-pi,-3,-2.4,-2,-pi/2,-0.9,-0.42,-0.1,0,0.1,0.42,0.9,pi/2,2,2.4,3,pi]
rng=np.random.default_rng(20270102);certs=0; aff=0; matcount=0
max_abserr=0;worst_dual=0;worst_psd=0;max_const=0;min_slack_pair=1
for bits in product(range(2), repeat=5):
 mask=np.array(bits).astype(bool)
 r=sum(bits)
 H=5*(B@mask)
 max_const=max(max_const,abs(abs(H).sum()/5-K[r]))
 for a in range(1,5):
  for b in range(5):
   v=rng.normal(size=5)+1j*rng.normal(size=5); inv=pow(a,-1,5);k=I
   assert max(abs(B@v[(a*I+b)%5] - np.exp(-2j*pi/N*inv*b*k)*(B@v)[(inv*k)%5])) < 1e-13
   aff+=1
 for th in tlist:
  e=complex(-1,0) if abs(th)==pi else np.exp(1j*th)
  ray=np.where(mask,e,1)
  for weak in [False,True]:
   s=ray.copy()
   center=None
   if weak and r==2 and th!=0:
    j1,j2=np.flatnonzero(mask);center=int(3*(j1+j2)%5);a=int((j1-center)%5)
    if abs(th)==pi: x=2*p
    else:
     def fx(x):
      v=x+lam*(e-1)
      return sum(weights*v.real/abs(v))
     x=brentq(fx,0,p*(1-e.real),xtol=2e-15)
    s[center]+=x
   c=B@s; delta=B@(s-1); obj=np.sum(abs(delta))
   expected=K[r]*abs(e-1) if center is None else sum(weights*abs(x+lam*(e-1)))/5
   max_abserr=max(max_abserr,abs(obj-expected));assert max(abs(c))<=1+3e-13
   if center is not None:min_slack_pair=min(min_slack_pair,1-max(abs(c)))
   # Dual certificate at candidate independently computed directly on all five UNSYMMETRIZED frame radii.
   active=abs(delta)>1.e-11
   subg=np.where(active,delta/np.where(active,abs(delta),1),0)
   if center is not None and abs(th)==pi:
    # Pull dual from normalized centered pair, first character zero at ±1, alpha=-1/2, then untranslate.
    kidx=a*I%5
    h=np.array([-1,-.5,1,1,-.5])
    subg=np.exp(2j*pi/N*center*I)*h[kidx]
   assert max(abs(subg))<=1+3e-13
   assert abs(np.real(np.vdot(subg,delta))-obj)<3e-12
   grad=(subg.conj()@B*ray).real
   if weak or r: 
    allowed=np.ones(5,dtype=bool) if weak else mask
    if np.any(allowed):worst_dual=min(worst_dual,min(grad[allowed]));assert min(grad[allowed])>=-2.e-11
   if center is not None:assert abs(grad[center])<2e-11
   certs+=1
   # Real source normalized on 40 labels; choose four +/- signed e orientations.
   cs=[c,np.conj(c[(-I)%5]),c,np.conj(c[(-I)%5])];rho=np.zeros((40,40),complex); ref=np.zeros_like(rho)
   for i,ci in enumerate(cs):
    for k,ck in enumerate(ci):
     o=10*i+2*k;rho[o:o+2,o:o+2]=np.array([[1,ck],[np.conj(ck),1]])/40
     ref[o:o+2,o:o+2]=np.array([[1,int(k==0)],[int(k==0),1]])/40
   er=np.linalg.eigvalsh(rho);worst_psd=min(worst_psd,min(er));assert abs(rho.trace()-1)<1e-14 and min(er)>-1e-12
   assert abs(sum(abs(np.linalg.eigvalsh(rho-ref)))/2-obj/10)<2e-13
   matcount+=1
out={'all_masks':32,'angles':len(tlist),'constraint_types':2,'nonsymmetrized_per_vertex_KKT_tests':certs,'affine_transform_tests':aff,'explicit_40x40_eigenspectra_and_trace_norms':matcount,'max_indicator_error':max_const,'max_closed_form_error':max_abserr,'min_gradient_roundoff':worst_dual,'min_state_eigenvalue_roundoff':worst_psd,'min_two_frame_coefficient_slack_on_grid':min_slack_pair}
print(json.dumps(out,indent=2));open('p1729-referee/numeric.json','w').write(json.dumps(out,indent=2)+'\n')
