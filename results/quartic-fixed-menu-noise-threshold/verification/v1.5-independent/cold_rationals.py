"""Independent sign certificates in midpoint t-coordinates, with exact Fraction arithmetic."""
import json, sys
from fractions import Fraction as R
from itertools import combinations
from pathlib import Path
data=json.loads(Path(sys.argv[1]).read_text())
wanted=list(zip(map(R,['0.2501','0.2544','0.25447121','0.254471211239','0.25447121123985764803']),[2,4,8,10,18]))
a,b=R(3,4),R(15,8)
def T(u):return u*(1+u*u)/2
def A(u):return 1/((1-u*u)**2*(1+u*u))
def line(u,m):return A(u)*(1+4*u*(m-T(u))/(1-u**4))
def ok_contact(t,q,k,ep):
    # Equivalent to gate <= q: at z = eps/q ensure r bounds half-target gap
    assert q>0
    z=ep/q
    return k*((b-t)**2-z*z)-2*z
checks=0; edges=0
for raw,(v,n) in zip(data,wanted,strict=True):
    assert v==R(raw['v']); m=T(v); delta=a-m; ep=delta*A(v)
    k=2*delta/((b-m-delta)*(b-m+delta)); ell=R(raw['l']); xmax=m-ell
    assert k==R(raw['k']) and ep==R(raw['eps']) and xmax==R(raw['X'])
    assert k*((b-ell)**2-(ell+a)**2)==2*(ell+a) and 0<k*(b-a)<1
    assert ell<0<m<a and a==m+delta and -a<m-delta
    assert ep/delta==A(v)
    m0=m; assert len(raw['cover'])==n
    for su,xx in raw['cover']:
        u=R(su); m1=ell if xx=='X' else m-R(xx)
        assert abs(u)<=R(2,5) and ell<=m1<m0
        for t in (m0,m1):
            assert ok_contact(t,line(u,t),k,ep)>=0; edges+=1
        m0=m1
    assert m0==ell
    xx=list(map(R,raw['pack'])); y=list(map(R,raw['Hlo']))
    assert len(xx)==len(y)==n
    for x,h in zip(xx,y):
        t=m-x; d=a-abs(t); assert ell<t<m and k*((b-t)**2-d*d)<2*d
        assert h>=R(3,5) and ok_contact(t,h,k,ep)<=0
    w={(raw['i'],raw['j']):R(raw['u']) for raw in raw['witness_pairs']}
    assert len(w)==len(raw['witness_pairs'])==n*(n-1)//2
    for i,j in combinations(range(n),2):
        u=w.pop((i,j)); ti=m-xx[i];tj=m-xx[j];tz=T(u)
        assert tj<tz<ti and abs(u)<=R(2,5)
        assert R(16,3)*(ti-tj)<y[i]+y[j]
        s=(tz-tj)/(ti-tj)
        assert s*y[i]+(1-s)*y[j]>A(u)
        checks+=1
    assert not w
    print('PASS v=',v,'n=',n,'closed endpoints and all interior pair obstructions')
print('PASS',edges,'endpoint inequalities and',checks,'strict unordered-pair obstructions.')
