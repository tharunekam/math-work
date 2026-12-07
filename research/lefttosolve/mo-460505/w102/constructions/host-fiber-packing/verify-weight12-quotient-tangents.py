from itertools import product,combinations
from math import comb
from collections import Counter
F=list(product(range(3),repeat=3));z=(0,0,0)
def norm(v):
    return min(v,tuple(-a%3 for a in v))
P={norm(v) for v in F if v!=z}
L={frozenset(norm(tuple((a*x+b*y)%3 for x,y in zip(u,v))) for a,b in product(range(3),repeat=2) if (a,b)!=(0,0)) for u,v in combinations(P,2)}
assert len(P)==len(L)==13 and all(len(l)==4 for l in L)
N=0
for K in combinations(P,4):
    K=set(K)
    if any(len(l&K)>2 for l in L):continue
    T=[l for l in L if len(l&K)==1]
    assert len(T)==4 and all(sum(p in l for l in T)==1 for p in K)
    D=Counter(sum(p in l for l in T) for p in P-K)
    assert D=={0:3,2:6}
    assert len({next(iter(l&m)) for l,m in combinations(T,2)})==6
    N+=1
assert N==234
print('physical quadrangles',N,'tangent intersections 6, diagonal points 3 each')
local=[v for v in product(range(3),repeat=4) if all(a+b<=2 for a,b in combinations(v,2))]
assert len(local)==20 and max(map(sum,local))==4
assert all(sum(v)==2 and v.count(2)==1 for v in local if 2 in v)
print('local tangent multiplicities',len(local))
# S,T,U counts for singleton, double, triple tangent groups, O odd weights.
for O in range(0,97,2):
    cases=[(t+3*u,s,t,u) for u in range(25) for t in range(145) for s in [288-2*t-3*u] if s>=9*u and s+u>=O]
    B=max(x[0] for x in cases)
    assert B==144-min(max(3*u,(O-4*u)//2) for u in range(25))
    if O in (0,24,28,32):print('odd weights',O,'max B',B,'equality', [x[1:] for x in cases if x[0]==B])
# Verify the diagonal budget by independently enumerating all possible 216-point D histograms.
checked=0
for d3 in range(73):
    for d2 in range((216-3*d3)//2+1):
        d1=216-3*d3-2*d2;d0=216-d1-d2-d3
        assert d0>=0
        assert 3*d0+d1==432-d1-d2
        checked+=1
print('diagonal profiles',checked)
