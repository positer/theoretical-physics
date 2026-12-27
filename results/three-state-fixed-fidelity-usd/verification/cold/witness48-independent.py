"""Independent eigenspace-minimum check, integer arithmetic in Z[omega], omega²+omega+1=0.
No use of the author's Fourier rows, Lean files, or prior cold-check code."""
from functools import reduce
from itertools import combinations,permutations
from fractions import Fraction as Q
def add(z,w): return (z[0]+w[0],z[1]+w[1])
def neg(z):return (-z[0],-z[1])
def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c-b*d
one=(1,0);zero=(0,0);omega=(0,1)
def prod(xs): return reduce(mul,xs,one)
def sm(xs):return reduce(add,xs,zero)
def det(M):
    if not M:return one
    return sm(mul(M[0][j],prod([((-1)**j,0),det([r[:j]+r[j+1:] for r in M[1:]])])) for j in range(len(M)))
def conj(z):a,b=z;return a-b,-b
for counts,P2,P3 in [((5,21,22),Q(105,256),Q(1155,2048)),((6,17,25),Q(51,128),Q(1275,2048))]:
    d=sum(counts);gates=[[prod([omega]*(j*k%3)) for k,n in enumerate(counts) for _ in range(n)] for j in range(3)]
    G=[[sm(mul(conj(a),b) for a,b in zip(x,y)) for y in gates] for x in gates] # numerators only
    Z=G[0][1];delta=prod([G[0][1],G[1][2],G[2][0]])
    assert Q(mul(Z,conj(Z))[0],d*d)==Q(91,768) and delta[1]!=0
    assert det(G)[1]==0 and Q(det(G)[0],d**3)==P3
    for k,p in [(2,P2),(3,P3)]:
        W=list(permutations(range(3),k)); raw=[[prod(G[i][j] for i,j in zip(w,v)) for v in W] for w in W]
        # Positive scalar clears denominators: den(p) * d^k * (word Gram - pI).
        H=[[add(mul(v,(p.denominator,0)),(-p.numerator*d**k if i==j else 0,0)) for j,v in enumerate(row)] for i,row in enumerate(raw)]
        assert all(H[i][j]==conj(H[j][i]) for i in range(6) for j in range(6))
        ds=[det([[H[i][j] for j in S] for i in S]) for n in range(1,7) for S in combinations(range(6),n)]
        assert len(ds)==63 and all(im==0 and re>=0 for re,im in ds) and ds[-1]==zero
        print(counts,'d',d,'k',k,'p',p,'fidelity',Q(91,768),'Im(loop)/sqrt(3)',Q(delta[1],2*d**3),'63 nonnegative minors, singular: true')
