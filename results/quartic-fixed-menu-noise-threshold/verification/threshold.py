#!/usr/bin/env python3
"""Exact rational bounds for the noise threshold in this note; no numerical optimizer."""
from fractions import Fraction as F

def P(t):
    return sum(c*t**j for j,c in enumerate((
        2193495633,-3220032879,-1584701094,3421116740,
        185413000,-1189426656,42571648,132489728)))
def U(x): return (1+x*x)*(1-3*x*x)
def W(x): return x+x**3
def K(x): return (1-x*x)*(1-x**4)**2
def sigma(s): return 40*(21+16*s*(1-s))/(63*(29-16*s*(1-s)))
def D(s): return 9*s/(2*(7-4*s))
def beta(s): return F(3,2)-D(s)
lo,hi=F("0.92609680840303"),F("0.92609680840304")
assert P(lo)>0>P(hi)
# P changes sign exactly once on (0,1] by the transformed polynomial Y.
for _ in range(80):
    m=(lo+hi)/2
    if P(m)>0: lo=m
    else: hi=m
def isolate_x(s):
    a,b=F(0),F(1,3)
    for _ in range(110):
        m=(a+b)/2
        if 2*m<sigma(s)*U(m): a=m
        else: b=m
    return a,b
# x decreases with s when s>1/2 (sigma decreases); K,U decrease in x.
xl,xh=isolate_x(hi)[0],isolate_x(lo)[1]
assert F(0)<xl<xh<F(1,3)
bl,bh=4*U(xh)/K(xl),4*U(xl)/K(xh)
al,ah=8*xl/K(xl),8*xh/K(xh)
# At s_c, v=x and both chords tie: epsilon_c=(D/8)(B+beta*A).
# D increases, beta decreases and all factors are positive.
el=D(lo)*(bl+beta(hi)*al)/8
eh=D(hi)*(bh+beta(lo)*ah)/8
assert F("0.66741708203416")<el<=eh<F("0.66741708203418")
print("Exact rational enclosure: 0.66741708203416 < epsilon_c < 0.66741708203418")
print("Midpoint display:",float((el+eh)/2))
