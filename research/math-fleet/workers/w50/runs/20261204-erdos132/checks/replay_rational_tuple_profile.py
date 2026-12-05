"""Exact rational specialization of a two-parameter rectangle and its center."""
from fractions import Fraction as Q
from itertools import combinations, product
import json

sites=[(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1)),(Q(1),Q(1)),(Q(1,2),Q(1,2))]
labels=[(Q(0),Q(0))]+[((x[0]-y[0])**2,(x[1]-y[1])**2) for x,y in combinations(sites,2)]

def profile(t,u):
    values=[a*t*t+b*u*u*(t+u) for a,b in labels]
    assert all(x>0 for x in values[1:])
    return tuple((x>y)-(x<y) for x,y in combinations(values,2))

cases=checks=templates=0
for i,j in product(range(1,16),repeat=2):
    t,u=Q(i,3),Q(j,5)
    original=profile(t,u)
    if not all(s!=0 or a==b for s,(a,b) in zip(original,combinations(labels,2))):
        continue
    templates+=1
    for k,st,su in product(range(1,8),(-1,1),(-1,1)):
        step=Q(1,2**k)
        for _ in range(100):
            qt,qu=t+st*step,u+su*step
            if qt>0 and qu>0 and profile(qt,qu)==original: break
            step/=2
        else: raise AssertionError('no preserved profile')
        hi=qt+qu+1
        assert 0<qt+qu<hi*hi
        cases+=1; checks+=len(original)
print(json.dumps({'templates':templates,'specializations':cases,'exact_pair_comparisons':checks},sort_keys=True))
