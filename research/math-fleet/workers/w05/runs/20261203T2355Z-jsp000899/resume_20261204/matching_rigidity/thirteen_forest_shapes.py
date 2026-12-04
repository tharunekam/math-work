"""Canonical near-opposite/short-edge data for forests on thirteen endpoints."""
from collections import Counter
from itertools import combinations
from thirteen_leaf_binary import shapes
def forest_shapes():
    out=set()
    for w,core,short,cov in shapes():
        for n in range(1,len(short)+1):
            for blocked in combinations(short,n):
                def transformed(k,d):
                    def mapped(S):return tuple(sorted((d*i+k+(0 if d==1 else -5))%13 for i in S))
                    return mapped(short),mapped(blocked)
                out.add(min(transformed(k,d) for k in range(13) for d in [1,-1]))
    return sorted(out)
if __name__=='__main__':
    candidates=forest_shapes()
    counts=Counter(len(blocked) for short,blocked in candidates)
    print('forest hull patterns by components',dict(sorted(counts.items())))
    print('total',len(candidates))
