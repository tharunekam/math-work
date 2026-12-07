"""Confirm the closed independence law against exact zero-block conditions."""
from fractions import Fraction as F
from itertools import combinations,product
import json
def independent_masks(n,edges):
    return [s for s in range(1<<n) if all(not (s>>i&1 and s>>j&1)for i,j in edges)]
def formula(w,edges,p,alphaf=None):
    n=len(w); d=1-p; best=F(0)
    if p<=F(1,2) and alphaf is not None:return alphaf
    for s in independent_masks(n,edges):
        forbidden=s
        for i,j in edges:
            if s>>i&1:forbidden|=1<<j
            if s>>j&1:forbidden|=1<<i
        val=sum(v for i,v in enumerate(w)if s>>i&1)+d*sum(v for i,v in enumerate(w)if not forbidden>>i&1)
        best=max(best,val)
    return best
def grid_test():
    es=list(combinations(range(4),2));controls=0
    for mask in range(64):
        E=[e for i,e in enumerate(es)if mask>>i&1]
        for w in [[1,1,1,1],[1,2,3,4]]:
            af=max(sum(a*t for a,t in zip(w,v)) for v in product([F(0),F(1,2),F(1)],repeat=4)
                   if all(v[i]+v[j]<=1 for i,j in E))
            for num in range(1,7):
                orig=0
                # Numerators of selected fractions in sixths; zero block criteria use exact integers.
                for v in product(range(7),repeat=4):
                    if all(v[i]+v[j]<=6 and (not v[i] or not v[j] or max(v[i],v[j])<=6-num) for i,j in E):
                        orig=max(orig,sum(a*t for a,t in zip(w,v)))
                assert F(orig,6)==formula(w,E,F(num,6),af)
                controls+=1
    return controls
w=[F(1,10)]+[F(9,50)]*5;edges=[(1+i,1+(i+1)%5)for i in range(5)]
for p in [F(1,2),F(5,9),F(3,5),F(1)]:
    assert formula(w,edges,p)==max(1-F(9,10)*p,F(23,50))
assert formula(w,edges,F(5,9))==F(1,2)
print(json.dumps({'integer_grid_host_weight_density_controls':grid_test(),'irregular_half_threshold':'5/9',
 'original_true_independence':'23/50','realized_fractional_independence':'11/20'},indent=2))
