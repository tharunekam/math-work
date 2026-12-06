"""Direct finite certificate audit; deliberately uses subsets, not rank recursion."""
from itertools import combinations
import json

def subsets(V):
    V = sorted(V)
    for k in range(len(V)+1):
        for S in combinations(V,k):
            yield set(S)

def rank(V,E):
    return max(len(S) for S in subsets(V) if all(not set(e)<=S for e in E))

def closed(S,E):
    return S | {v for u,v in E if u in S} | {u for u,v in E if v in S}

def cost(V,E,r):
    a=rank(V,E)
    return min(len(D) for D in subsets(V) if rank(V-D,E)<=a-r)

V=set(range(10))
E={(0,1),(0,2),(0,7),(1,3),(1,6),(1,9),(2,3),(2,5),(3,4),(3,8),
   (4,7),(5,9),(6,8),(7,9),(8,9)}
X={2,4}; K={2,5,4,7}
poly=[sum(all(not set(e)<=set(S) for e in E) for S in combinations(V,k)) for k in range(11)]
d2,d3=cost(V,E,2),cost(V,E,3)
boundary=sorted((list(e),len(closed(set(e),E))) for e in E if len(set(e)&X)==1)
Z=closed(K,E)
assert all(rank(set(S),E)>=2 for S in combinations(V,3))
assert poly==[1,10,30,33,11,0,0,0,0,0,0]
assert [d2,d3]==[5,8]
assert {e for e in E if set(e)<=K}=={(2,5),(4,7)}
assert len(Z)==7<d3 and rank(V-Z,E)==2
assert all(s>=d2 for e,s in boundary)
out={"strict_matching":{"independence_polynomial":poly,"rank":4,"d2":d2,"d3":d3,
       "boundary_neighborhood_sizes":boundary,"closed_matching":sorted(Z),
       "complement_rank":rank(V-Z,E)}}

V=set(range(7)); E={tuple(sorted((i,(i+1)%7))) for i in V}; X={0,2,4}; Y={5,6}
a=rank(V,E)
assert a==rank(V-Y,E)==3 and rank(X,E)==3
assert all(rank(V,E-{e})==a+1 for e in E)
assert cost(V,E,1)==3
surviving=sorted((list(e),rank(V-Y,E-{e})) for e in E if set(e)<=V-Y)
assert all(r==a for e,r in surviving)
assert all(len(closed({v},E)&X)==2 for v in V-Y-X)
out["C7_puncture"]={"rank":a,"d1":3,"puncture":sorted(Y),"split":sorted(X),
    "surviving_edge_deletion_ranks":surviving,"rank_after_puncture":a}
print(json.dumps(out,indent=2))
