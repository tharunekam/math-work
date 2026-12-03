"""Test all isomorphism types of two triangles and one simple 3/4-cycle."""
from collections import Counter
from itertools import combinations,permutations
import json
def column(t):
    result={}
    for i,v in enumerate(t):
        w=t[(i+1)%len(t)]
        result[tuple(sorted((v,w)))]=1 if v<w else -1
    return result
counts=Counter();hist=Counter()
T=(0,1,2)
for overlap in range(4):
    U=tuple(range(overlap))+tuple(range(3,3+3-overlap))
    V=range(10-overlap)
    for k in (3,4):
        for four in combinations(V,k):
            for order in permutations(four[1:]):
                if order[0]>order[-1]:continue
                Q=(four[0],)+order
                cols=list(map(column,(T,U,Q)))
                rows=[[a.get(e,0),b.get(e,0),c.get(e,0)] for a,b,c in [cols] for e in set.union(*(set(z) for z in cols))]
                for x,y in combinations(rows,2):
                    for i,j in ((0,1),(1,2),(0,2)):
                        v=x[i]*y[j]-x[j]*y[i];assert abs(v)<=1
                        counts['two_minors']+=1
                for x,y,z in combinations(rows,3):
                    a,b,c=x;d,e,f=y;g,h,i=z
                    v=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
                    assert abs(v)<=1;hist[abs(v)]+=1
                counts['configurations']+=1
print(json.dumps({'checks':counts,'three_minor_absolute_histogram':hist},indent=2))
