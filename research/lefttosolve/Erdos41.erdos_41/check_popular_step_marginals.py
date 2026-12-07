"""Exact six-record, marginal-capacity and physical-window checks on finite B3 rows."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
import json


def defect(v):
    return sum(v[:3])-sum(v[3:])


def audit(row):
    n=len(row)
    triples=list(combinations_with_replacement(row,3))
    assert len({sum(x) for x in triples})==len(triples)
    counts=Counter(defect(t) for t in product(row,repeat=6))
    primitive=[(t,defect(t)) for t in permutations(row,6)]
    good=Counter(d for _,d in primitive)
    for d,m in counts.items():
        assert m<=6*n**3
        if d: assert m-good[d]<=72*n**2
    max_positive=max_mixed=0
    projections=0
    for I in combinations(range(6),3):
        unsigned = I==(0,1,2) or I==(3,4,5)
        fibers=Counter((d,tuple(t[i] for i in I)) for t,d in primitive)
        largest=max(fibers.values())
        assert largest <= (6 if unsigned else 2)
        if unsigned: max_positive=max(max_positive,largest)
        else: max_mixed=max(max_mixed,largest)
        projections+=len(primitive)
    triangle=Counter(sum(x) for x in product(row,repeat=3))
    groups_tested=0
    for H in (2,3,7,12,24,50):
        for step in (1,2,3,5,11,17,41):
            groups=Counter()
            for label,m in triangle.items():
                groups[(label%step,label//(H*step))]+=m
            collisions=sum(x*x for x in groups.values())
            assert collisions*len(groups)>=n**6
            assert collisions<=counts[0]+2*sum(counts[k*step] for k in range(1,H))
            assert len(groups)*H<=3*max(row)+step*H
            groups_tested+=1
    return dict(sites=n,allSextuples=n**6,primitiveOrderedSextuples=len(primitive),
                projectionChecks=projections,positiveTripleFiberMaximum=max_positive,
                mixedTripleFiberMaximum=max_mixed,stepWindows=groups_tested)


if __name__=='__main__':
    print(json.dumps([audit((0,1,4,26,38,83,126)),audit((0,1,4,26,38,83,126,300))],indent=2))
