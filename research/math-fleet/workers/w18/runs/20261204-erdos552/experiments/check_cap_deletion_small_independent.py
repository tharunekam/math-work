"""Independent direct polynomial arithmetic and all-codegree check at q=64."""
import json
from collections import Counter
from itertools import combinations

q, s = 64, 4

def mul(a, b):
    v = 0
    for i in range(6):
        if b & (1 << i):
            v ^= a << i
    for i in range(10, 5, -1):
        if v & (1 << i):
            v ^= 0x43 << (i - 6)
    return v

M = [[mul(a, b) for b in range(q)] for a in range(q)]
assert all(set(M[a]) == set(range(q)) for a in range(1, q))
K = [a for a in range(q) if M[M[a][a]][M[a][a]] == a]
assert len(K) == s
alpha = next(a for a in range(q) if a not in K)
alpha2 = M[alpha][alpha]
slopes = {M[t][alpha] ^ M[M[t][t]][alpha2] ^ k for t in K[:-1] for k in K}
B = {(0, b) for b in K if b} | {(a, M[a][z]) for a in K if a for z in slopes}
R = slopes | {q}
inv = [0] + [M[a].index(1) for a in range(1, q)]
affine = [(a, b) for a in range(q) for b in range(q) if (a or b) and (a,b) not in B]
ray = {v: M[v[1]][inv[v[0]]] if v[0] else q for v in affine}
loss = {v: sum((M[v[0]][y] ^ M[v[1]][x]) == 1 for x,y in B) for v in affine}
unsafe = {ray[v] for v in affine if loss[v] >= 2}
safe = sorted(set(range(q+1))-R-unsafe)
assert len(safe) == 28
A = R | set(safe[:len(R)])
# Explicit adjacency of the retained affine and absolute vertices; p0 is deleted.
vertices = affine + [(q, r) for r in range(q+1) if r not in A]
N = len(vertices)
assert N == q*q-1
adj = [[] for _ in vertices]
for i, (a,b) in enumerate(affine):
    ma, mb = M[a], M[b]
    for j in range(i):
        x,y = affine[j]
        if ma[y] ^ mb[x] == 1:
            adj[i].append(j)
            adj[j].append(i)
abs_idx = {r:i for i,(a,r) in enumerate(vertices) if a==q}
for i,v in enumerate(affine):
    j=abs_idx.get(ray[v])
    if j is not None:
        adj[i].append(j)
        adj[j].append(i)
# All pairs of distinct neighbors of every vertex must occur only once.
seen=bytearray(N*N)
pairs=0
for nbrs in adj:
    for u,v in combinations(sorted(nbrs),2):
        index=u*N+v
        assert not seen[index], (u,v)
        seen[index]=1
        pairs+=1
hist=Counter(map(len,adj))
assert min(hist)==q-1
edges=sum(map(len,adj))//2
assert edges-q*N//2==51
print(json.dumps(dict(q=q,retained_vertices=N,safe_extra_rays=len(safe),min_degree=min(hist),edges=edges,surplus=edges-q*N//2,all_two_path_endpoint_pairs_checked=pairs,degree_histogram=dict(hist)),sort_keys=True,indent=2))
