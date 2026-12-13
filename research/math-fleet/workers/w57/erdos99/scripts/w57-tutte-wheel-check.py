from itertools import combinations
from functools import lru_cache
import json, sys

def patch(side):
    points = [(i,j) for i in range(side) for j in range(side)]
    edges = [(a,b) for a,b in combinations(range(len(points)),2)
             if (lambda x,y: x*x+x*y+y*y == 1)(points[a][0]-points[b][0], points[a][1]-points[b][1])]
    E = set(edges)
    triangles = [t for t in combinations(range(len(points)),3)
                 if all(e in E for e in combinations(t,2))]
    return points, edges, triangles

P,E,T = patch(4)
tm = [sum(1<<v for v in t) for t in T]
subset_tests = 0
for s in range(1<<len(P)):
    k = s.bit_count()
    if k < 2: continue
    f = sum((s&t).bit_count()>=2 for t in tm)
    assert f <= 3*k-4, (s,k,f)
    subset_tests += 1

P,E,T = patch(3)
edge_id = {e:i for i,e in enumerate(E)}
hit_masks = [sum(1<<edge_id[e] for e in combinations(t,2)) for t in T]
labels = 0
min_match = len(P)
for mask in range(1<<len(E)):
    if not all(mask&h for h in hit_masks): continue
    adj = [0]*len(P)
    for i,(a,b) in enumerate(E):
        if mask>>i&1:
            adj[a] |= 1<<b
            adj[b] |= 1<<a
    @lru_cache(None)
    def nu(s):
        if not s: return 0
        v = (s&-s).bit_length()-1
        rest = s^(1<<v)
        ans = nu(rest)
        others = rest&adj[v]
        while others:
            bit = others&-others
            ans = max(ans,1+nu(rest^bit))
            others ^= bit
        return ans
    m = nu((1<<len(P))-1)
    assert len(T)<=6*m, (mask,m)
    min_match = min(min_match,m)
    labels += 1
print(json.dumps(dict(python=sys.version.split()[0],subset_tests=subset_tests,triangle_hitting_labelings=labels,small_patch_triangles=len(T),minimum_matching=min_match,discrepancies=0),indent=2))
