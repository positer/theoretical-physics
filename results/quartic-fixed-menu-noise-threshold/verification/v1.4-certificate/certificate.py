from fractions import Fraction as F
from math import comb
from itertools import combinations
a,b=F(3,4),F(15,8)
def T(u):return (u+u**3)/2
def D(u):return 1/((1-u*u)*(1-u**4))
def ab(u):
 k=(1-u**2)*(1-u**4)**2
 return (1-2*u*u-3*u**4)/k,4*u/k
def chord(x,h):return h/(16*((b-x)**2-h*h))
def edges(R):return ((b-a-1/(1/(b+a)+32*R))/2,(b+a-1/(1/(b-a)-32*R))/2)
def dot(q,r):return [sum((qi*rj for i,qi in enumerate(q) for j,rj in enumerate(r) if i+j==n),F(0)) for n in range(len(q)+len(r)-1)]
def gateBerns(X,Y,ar,br):
 # t=X+(Y-X)z; y=ar+br*t
 y=[ar+br*X,br*(Y-X)]
 bb=[b-X,X-Y]; pol=dot(dot(bb,bb),dot(y,y))
 pol=[16*U*coef for coef in pol];pol[0]-=16*U*eps**2
 for i in range(2):pol[i]-=eps*y[i]
 return [sum(pol[j]*F(comb(i,j),comb(4,j)) for j in range(i+1)) for i in range(5)]
v=F(253,1000);eps=(a-T(v))*D(v);r=chord(T(v),a-T(v))
assert (eps,r)==(F(87914694500000000,133165157503793247),F(1230805723,84809006028))
L=r+F(371954,10**14);U=r+F(371956,10**14)
X=list(map(F,['-11586109257383/400000000000000','3949560751333/31250000000000','336492020538579/2500000000000000']))
Y=list(map(F,['4578093799456242966846196471/5000000000000000000000000000','2127691961676503657164072357/2000000000000000000000000000','10727811153017605193275561263/10000000000000000000000000000']))
assert X==sorted(X)
for i,(x,y) in enumerate(zip(X,Y)):
 h=eps/y
 assert 0<h<a-abs(x) and h<b-x and chord(x,h)-L>F(3,10**31)
 print('chord',i,'x',x,'y',y,'h',h,'room',float(a-abs(x)-h),'excess over lower',float(chord(x,h)-L))
for ((i,j),u) in zip(combinations(range(3),2),map(F,['.22526652284555','.22667','.25262034058327'])):
 z=T(u);q=((X[j]-z)*Y[i]+(z-X[i])*Y[j])/(X[j]-X[i])-D(u)
 assert X[i]<z<X[j] and 0<u<F(27,100) and q>F(5,10**13)
 assert F(16,3)*(X[j]-X[i])<Y[i]+Y[j] # |A| <=32/3 since fourth forward difference on five equally spaced probes
 print('pair',i,j,'u',u,'positive slack',float(q),'opposite sign slack',float(Y[i]+Y[j]-F(16,3)*(X[j]-X[i])))
u,w=F('.22526652284555'),F('.25262034058327')
A,B=ab(u);C,V=ab(w);m=(C-A)/(B-V);l,t=edges(U)
assert -a<l<0<m<t<a and B>0 and V>0 and A+B*l>0 and C+V*m>0
print('upper menu parameters',u,w,'split',float(m),'l,t',float(l),float(t))
for x,ee,g,k in [(l,m,A,B),(m,t,C,V)]:
 cs=gateBerns(x,ee,g,k)
 print('degree four Bernstein coefficients',*[float(q) for q in cs]);assert all(q>F(4,10**13) for q in cs)
print('strict lower excess',L-r,'upper excess',U-r,'width',U-L)
print('relative gap interval',float((L-r)/r),float((U-r)/r))
