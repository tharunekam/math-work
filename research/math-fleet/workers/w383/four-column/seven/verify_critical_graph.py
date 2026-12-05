"""Independently reconstruct the equality graph on ten Rule 30 context sites.

All allowed exterior bits are enumerated. Reachability is computed by Boolean
transitive closure, independent of the exploratory SCC implementation.
"""
from functools import cache
import hashlib
import json

N = 1 << 10
cycle = [14, 3, 13, 5, 12, 7, 9]
next_row = dict(zip(cycle,cycle[1:]+cycle[:1]))
edges = [[] for _ in range(N)]
for u in range(N):
    cells = [(u >> i) & 1 for i in range(10)]
    for a in range(2):
        for b in range(2):
            old = [a] + cells + [b]
            updated = [old[k-1] ^ (old[k] | old[k+1]) for k in range(1,11)]
            v = sum(x << i for i,x in enumerate(updated))
            row = sum(x << i for i,x in enumerate(old[:4]))
            cost = 7*(4-sum(old[:4]))-11
            edges[u].append((v,cost,row))
assert sum(map(len,edges)) == 4096
dist = [0]*N
for i in range(N):
    nxt = dist.copy()
    for u in range(N):
        for v,cost,_ in edges[u]:
            nxt[v] = min(nxt[v],dist[u]+cost)
    if nxt == dist:
        break
    dist = nxt
else:
    raise ValueError('a negative cycle prevents this potential')
phi = [x-min(dist) for x in dist]
assert min(phi)==0 and max(phi)==15
equal = [[] for _ in range(N)]
back = [[] for _ in range(N)]
for u in range(N):
    for v,cost,row in edges[u]:
        slack = phi[u]+cost-phi[v]
        assert slack>=0
        if slack==0:
            equal[u].append((v,row))
            back[v].append(u)
# Positive-length reachability; do not initially add a reflexive diagonal.
reach = [sum(1 << v for v in {v for v,_ in out}) for out in equal]
for k in range(N):
    bit = 1<<k
    targets = reach[k]
    for i,r in enumerate(reach):
        if r & bit: reach[i] |= targets
core = {u for u,targets in enumerate(reach) if targets>>u & 1}
node_mask = sum(1<<u for u in core)
assert core and all(reach[u] & node_mask == node_mask for u in core)
pairs = {(r,s) for u in core for v,r in equal[u] if v in core
               for z,s in equal[v] if z in core}
assert pairs == set(next_row.items())
internal_edges=sum(v in core for u in core for v,_ in equal[u])
@cache
def reach_core(u,rev=False):
    if u in core: return 0
    nbr = back[u] if rev else [v for v,_ in equal[u]]
    return max([1+reach_core(v,rev) for v in nbr]+[-100000])
@cache
def outside_edges(u):
    return max([1+outside_edges(v) for v,_ in equal[u] if v not in core]+[0])
outside = set(range(N)) - core
prefix=max(reach_core(u) for u in outside)
suffix=max(reach_core(u,True) for u in outside)
avoid=max(outside_edges(u) for u in outside)
assert (len(core), internal_edges, sum(map(len,equal)),prefix,suffix,avoid)==(76,148,1570,7,17,16)
summary=dict(states=N, edges=4096, potential_sha256=hashlib.sha256(bytes(phi)).hexdigest(),
    potential_span=15, equality_edges=sum(map(len,equal)),
    unique_cyclic_scc_nodes=len(core), internal_equality_edges=internal_edges,
    projected_successors=sorted(pairs), max_transient_prefix_edges=prefix,
    max_transient_suffix_edges=suffix, max_edges_wholly_outside_scc=avoid,
    maximum_single_seed_zero_slack_run_additive_cost=2*prefix+7+suffix)
print(json.dumps(summary,indent=2))
