"""Exact finite joins for small exhaustive factors and the rational rank-four illustration."""
from fractions import Fraction
from itertools import combinations
from math import comb
import json

def families(n,r,k):
    edges=list(combinations(range(n),r))
    cliques=[set(combinations(c,r)) for c in combinations(range(n),k)]
    return [set(e for i,e in enumerate(edges) if mask>>i&1) for mask in range(1<<len(edges))
            if all(any(not(mask>>edges.index(t)&1) for t in clique) for clique in cliques)]

def join(a,b,m,n,r):
    left={tuple(e) for e in a}
    right={tuple(m+x for x in e) for e in b}
    mixed={e for e in combinations(range(m+n),r) if min(e)<m<=max(e)}
    return left|right|mixed
count=0
for r,m,n,k,l in [(2,3,3,3,3),(2,3,4,3,4),(3,4,4,4,4),(3,4,4,3,4),(4,4,5,4,5)]:
    for a in families(m,r,k):
        for b in families(n,r,l):
            out=join(a,b,m,n,r)
            assert comb(m+n,r)-len(out)==comb(m,r)-len(a)+comb(n,r)-len(b)
            assert all(not set(combinations(s,r))<=out for s in combinations(range(m+n),k+l-1))
            count+=1
rank4=1-Fraction(2,5)**4-Fraction(5,16)*Fraction(3,5)**4
assert rank4==Fraction(9339,10000)
print(json.dumps({'tested_joins':count,'uniformities':[2,3,4],'rank_four_rational_lower':str(rank4)}))
