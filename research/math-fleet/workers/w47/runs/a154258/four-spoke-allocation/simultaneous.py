from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
import json
from math import prod
P=(7,11,13,17,19,23,29,31)
BASES=((2,0),(4,0),(2,2),(4,2))
rows={tuple(r['support']):r for r in json.load(open('support_receipts.json'))}
def subsets(A):return [S for k in range(len(A)+1) for S in combinations(A,k)]
for base in BASES:
    w={S:sum(F(a[0]) for a in r['costs'][str(base)]) for S,r in rows.items()}
    q={():F(1)}
    for V in subsets(P):
        if not V or len(V)>4:continue
        q[V]=q[V[1:]]-sum(w[S]*q[tuple(x for x in V if x not in S)] for S in subsets(V) if S and V[0] in S)
        assert q[V]>0
    @lru_cache(None)
    def opt(V):
        if not V:return F(1),()
        return min((q[S]*opt(tuple(x for x in V if x not in S))[0],(S,)+opt(tuple(x for x in V if x not in S))[1]) for S in subsets(V) if S and V[0] in S and len(S)<=4)
    val,part=opt(P);assert val>0
    # Any subset of P can be extended with singleton components. Their factors <=1.
    assert all(opt(V)[0]>=val for V in subsets(P))
    print('base',base,'universal partition lower bound',val,float(val),'minimizer',part)
    a=(7,11,13,17); b=(19,23,29,31)
    print('explicit disjoint four-spoke pair',q[a]*q[b],float(q[a]*q[b]))
