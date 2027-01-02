"""Exact replay of every witness; no floating point and no square roots.
Input: interior.json. Proof assumptions only actual D/T/adapter and convexity for upper."""
from fractions import Fraction as Q
from pathlib import Path
import json
a=Q(3,4); b=Q(15,8)
def T(u):return (u+u**3)/2
def D(u):return 1/((1-u*u)*(1-u**4))
def P(u):return 4*u/((1-u*u)*(1-u**4)**2)
def run(r):
    v=Q(r['v']);t=T(v); e=(a-t)*D(v);k=2*(a-t)/((b-t)**2-(a-t)**2)
    l=(k*(b+a)*(b-a)-2*a)/(2+2*k*(b+a));X=t-l
    assert (e,k,l,X)==tuple(Q(r[a]) for a in ('eps','k','l','X'))
    assert -Q(1,20)<l<0<t<Q(3,20) and 0<X<Q(1,5)
    assert 2*e/(k*(b+Q(1,20))**2)>Q(3,5) and (Q(16,3)*X<2*Q(3,5))
    def gatepoly(f,x):return k*(b-t+x)**2*f*f-2*e*f-k*e*e
    def at(u,x):
        assert abs(u)<=Q(27,100)
        return D(u)+P(u)*(t-x-T(u))
    def strict(x):
        z=t-x; h=a-abs(z); return 0<h and 2*h>k*((b-z)**2-h*h)
    x=Q(0); C=0
    for uu,y in r['cover']:
        u=Q(uu);y=X if y=='X' else Q(y)
        assert x<y<=X
        for xx in [x,y]:
            f=at(u,xx); assert 0<f and gatepoly(f,xx)>=0
            C+=1
        x=y
    assert x==X
    pack=[Q(z) for z in r['pack']]; Hlo=[Q(z) for z in r['Hlo']]
    assert len(pack)==len(r['cover'])==len(Hlo)
    for x,h in zip(pack,Hlo):
        assert 0<x<X and strict(x) and Q(3,5)<h and gatepoly(h,x)<=0
    pairs={(w['i'],w['j']):Q(w['u']) for w in r['witness_pairs']}
    assert set(pairs)=={(i,j) for i in range(len(pack)) for j in range(i+1,len(pack))}
    margin=[]
    for (i,j),u in pairs.items():
        x,y=pack[i],pack[j]; z=t-T(u)
        assert abs(u)<=Q(27,100) and x<z<y
        gap=((y-z)*Hlo[i]+(z-x)*Hlo[j])/(y-x)-D(u)
        assert gap>0
        margin.append(gap)
    # Print exact order-of-magnitude certificate of least pairwise margin.
    decade=0
    while min(margin)<Q(10)**(-decade):decade+=1
    print('v',r['v'],'n',len(pack),'all-interior',True,'cover_checks',C,'all_pairs',len(pairs),'margin >= 1e-%d'%decade)
if __name__=='__main__':
    for r in json.loads(Path(__file__).with_name('interior.json').read_text()):run(r)

