from itertools import combinations, product
from collections import Counter
import json

n = 11
edges = [(0,3),(0,4),(0,7),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(2,7),(2,8),(3,5),(3,9),(4,6),(4,10),(5,10),(6,9),(7,10),(8,9),(9,10)]
V = set(range(n))
X = {1,2}
Q = {6,8}
K = X | Q
E = {frozenset(e) for e in edges}

def subsets(s):
    s = sorted(s)
    return [frozenset(t) for k in range(len(s)+1) for t in combinations(s,k)]

def ind(S,e=E):
    return all(not f <= S for f in e)

assert all(not all(frozenset(e) in E for e in combinations(T,2)) for T in combinations(V,3))
indsets = sorted([s for s in subsets(V) if ind(s)],key=len,reverse=True)
ranks = {S:next(len(I) for I in indsets if I <= S) for S in subsets(V)}
a = ranks[frozenset(V)]
d = [min(n-len(S) for S,r in ranks.items() if r <= a-i) for i in range(a+1)]

def closed(S):
    return S | {w for w in V if any(frozenset((v,w)) in E for v in S)}

assert ranks[frozenset(K)] == 2 and len(closed(K)) < d[3]
locked = cutchecks = locked_positive = 0
for p in subsets(X):
    for q in subsets(V-X):
        if not ind(q):
            continue
        r = ranks[p|q]
        if r >= a or len(closed(p|q)) >= d[r+1]:
            continue
        locked += 1
        if len(p)+len(q)>r:
            locked_positive += 1
        for A in subsets(p):
            for D in subsets(q):
                cutchecks += 1
                assert sum(frozenset((u,v)) in E for u in A for v in D) >= 2*(len(A)+len(D)-r)

# Explicit edge tests, not a matching formula or a rank recurrence.
boundary = [(x,u) for x in sorted(X) for u in sorted(V-X) if frozenset((x,u)) in E]
verts = [(v,i) for v in sorted(V) for i in ([0,1] if v in X else [0])]
Ssets = sorted(subsets(verts),key=len,reverse=True)
rhist, uhist = Counter(), Counter()
uniformsafe = 0
for bits in product([0,1],repeat=len(boundary)):
    c = dict(zip(boundary,bits))
    F = set()
    for u,v in E:
        if u in X:
            u,v = v,u
        if v in X:
            F.add(frozenset(((u,0),(v,c[v,u]))))
        else:
            F.add(frozenset(((u,0),(v,0))))
    for x in X:
        for y in X:
            if not any(c.get((x,u)) == 0 and c.get((y,u)) == 1 for u in V-X):
                F.add(frozenset(((x,0),(y,1))))
    r = next(len(S) for S in Ssets if ind(S,F))
    rhist[r] += 1
    ru = max(next(len(S) for S in Ssets if all(v not in X or i==b for v,i in S) and ind(S,F)) for b in [0,1])
    uhist[ru] += 1
    if ru <= a:
        uniformsafe += 1
    assert r > a
print(json.dumps(dict(n=n,edges=edges,X=sorted(X),Q=sorted(Q),a=a,cost=d,closed=sorted(closed(K)),complement_rank=ranks[frozenset(V-closed(K))],locked_uniform_pools=locked,locked_positive_deficit_pools=locked_positive,capacity_cut_checks=cutchecks,signings=2**len(boundary),augmented_rank_histogram=dict(rhist),uniform_rank_histogram=dict(uhist),global_uniform_safe=uniformsafe,passed=True),indent=2))
