from fractions import Fraction as Q
from itertools import product
from math import isqrt
import json
import sympy as sp

T,Z=sp.symbols('T Z')
P=[(0,0),(1,Z),(-Z,1),(1-Z,1+Z),(2,0)]
H=T-2
F=Z**2-T
N=[(H*x,H*y) for x,y in P]
labels=list(product(range(len(P)),repeat=2))
def sq(A,i,j):
    return sp.expand(sum((A[i][k]-A[j][k])**2 for k in (0,1)))
D=[sq(P,i,j) for i,j in labels]
M=[sq(N,i,j) for i,j in labels]
assert all(sp.expand(m-H**2*d)==0 for m,d in zip(M,D))
rem=lambda p:sp.Poly(p,Z).rem(sp.Poly(F,Z)).as_expr()
R=[rem(d) for d in D]
MR=[rem(m) for m in M]
identities=0
for i,j in product(range(len(labels)),repeat=2):
    if sp.expand(R[i]-R[j])==0:
        assert rem(M[i]-M[j])==0
        identities+=1

def coeffs(p,t):
    a,b=(sp.Poly(p,Z).nth(k).subs(T,sp.Rational(t.numerator,t.denominator)) for k in (0,1))
    return Q(int(a.p),int(a.q)),Q(int(b.p),int(b.q))

def sign(a,b,t,emb):
    b*=emb
    if not b: return (a>0)-(a<0)
    if not a: return (b>0)-(b<0)
    if (a>0)==(b>0): return (a>0)-(a<0)
    d=a*a-t*b*b
    if not d: return 0
    return ((a>0)-(a<0))*((d>0)-(d<0))

def profile(values,t,emb):
    cs=[coeffs(p,t) for p in values]
    return tuple(sign(a-c,b-d,t,emb) for (a,b),(c,d) in product(cs,repeat=2))

cases=comparisons=collisions=denominator_controls=0
for n,d in product(range(1,15),range(1,8)):
    t=Q(n,d)
    if t==2:
        denominator_controls+=1
        continue
    if isqrt(t.numerator)**2==t.numerator and isqrt(t.denominator)**2==t.denominator: continue
    for emb in (-1,1):
        base=profile(R,t,emb)
        # Only genuinely polynomial equalities are permitted by the presentation.
        if base.count(0)!=identities:
            collisions+=1
            continue
        for direction in (-1,1):
            for power in range(3,30):
                q=t+direction*Q(1,2**power)
                if q<=0 or q==2: continue
                if profile(MR,q,emb)==base: break
            else: raise AssertionError('no guarded rational specialization')
            assert profile(R,t,emb)==profile(MR,q,emb)
            cases+=1
            comparisons+=len(base)
assert cases>0 and denominator_controls>0
print(json.dumps(dict(symbolic_scaling=len(D),polynomial_equalities=identities,placements=cases,comparisons=comparisons,accidental_equality_controls=collisions,zero_denominator_controls=denominator_controls)))
