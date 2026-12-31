#!/usr/bin/env python3
"""Exact scalar checks for the one-point three-read proof (no dependencies)."""
from fractions import Fraction as Q
from math import comb

a,b=Q(3,4),Q(15,8)
v=Q(253,1000)
def T(u): return (u+u**3)/2
def D(u): return 1/((1-u**2)*(1-u**4))
def line(u,t): return (1-2*u**2-3*u**4+4*u*t)/((1-u**2)*(1-u**4)**2)
def chord(t,d): return d/(16*((b-t)**2-d*d))
def gate(t,y): return 16*r*((b-t)**2*y*y-e*e)-e*y
e=Q(87914694500000000,133165157503793247)
r=Q(1230805723,84809006028)
h=a-T(v)
assert h*D(v)==e and chord(T(v),h)==r

# Recover exactly the degree <=4 gate in x=(t-left)/(right-left).
# Each Lagrange basis is converted to power basis then to Bernstein.
def coeffs(f):
    nodes=[Q(i,4) for i in range(5)]
    power=[Q(0)]*5
    for i,z in enumerate(nodes):
        p=[f(z)]
        for j,w in enumerate(nodes):
            if i==j: continue
            a1=[Q(0)]*(len(p)+1)
            for k,x in enumerate(p):
                a1[k]-=w*x/(z-w)
                a1[k+1]+=x/(z-w)
            p=a1
        power=[x+y for x,y in zip(power,p)]
    return [sum(power[j]*Q(comb(k,j),comb(4,j)) for j in range(k+1)) for k in range(5)]
L,M,N,U=-Q(3,100),Q(1046,10000),Q(13076,100000),T(v)
assert L<M<N<U==Q(269194277,2000000000)
for i,(s,t,u) in enumerate([(L,M,Q(4,25)),(M,N,Q(6,25)),(N,U,v)]):
    assert min(line(u,s),line(u,t))>0
    def f(x):
        z=s+(t-s)*x
        return gate(z,line(u,z))
    beta=coeffs(f)
    assert all(z>0 for z in beta[:4])
    assert (beta[4]==0 if i==2 else beta[4]>0)
    print("piece",i+1,"Bernstein signs",[int(z>0) for z in beta])
for t in [-a,L,U,a]:
    assert chord(t,a-abs(t))<=r

t0,tb=-Q(181,6250),Q(127,1000)
w,top=Q(9,40),Q(2,5)
tw=T(w)
y0,yb=e/(a+t0),line(v,tb)+Q(1,200000)
assert t0<tw<tb and y0>0 and yb>0
for t,d in [(t0,a+t0),(tb,e/yb)]:
    assert 0<d<=a-abs(t) and d*abs(line(v,t))<=e and chord(t,d)>r
equal_sign=((tb-tw)*y0+(tw-t0)*yb)/(tb-t0)-D(w)
different_sign=(y0+yb)/(tb-t0)-(1+D(top))/T(top)
assert equal_sign>Q(1,20000) and different_sign>3
print("equal-sign excess (exact):",equal_sign)
print("opposite-sign excess (exact):",different_sign)
print("PASS (one fixed noise only)")
