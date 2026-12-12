#!/usr/bin/env python3
"""Exact full-leave transport checks and scalar near-square profiles."""
from collections import Counter, defaultdict
from itertools import combinations
import json
import networkx as nx

counts = Counter()
examples = {}

def graph_check(G):
    if not G:
        return
    N = {v: set(G[v]) for v in G}
    d, D = min(map(len, N.values())), max(map(len, N.values()))
    if d < 1 or any(len(N[u] & N[v]) > 1 for u, v in combinations(G, 2)):
        return
    counts['actual_graphs'] += 1
    assert D * (d - 1) <= len(G) - 1
    L = nx.Graph()
    L.add_nodes_from(G)
    L.add_edges_from((u, v) for u, v in combinations(G, 2) if not N[u] & N[v])
    for v in G:
        assert L.degree(v) == len(G)-1-sum(len(N[w])-1 for w in N[v])
        counts['actual_leave_degree_rows'] += 1
    by_degree = defaultdict(list)
    for K in nx.connected_components(L):
        kk, rr = {len(N[v]) for v in K}, {L.degree(v) for v in K}
        if len(kk) == len(rr) == 1:
            by_degree[next(iter(kk))].append((next(iter(rr)), K))
    for k, comps in by_degree.items():
        # The theorem allows any selected subfamily.
        fams = [comps] + [comps[:i]+comps[i+1:] for i in range(len(comps)) if len(comps)>1]
        for fam in fams:
            grp = defaultdict(set)
            for r,K in fam:
                grp[r] |= K
            S = set().union(*grp.values())
            E = set(G)-S
            r0 = max(grp, key=lambda r: len(grp[r]))
            M, e, m = len(S), len(E), len(grp[r0])
            b = M-m
            P = 0
            for (r,R),(s,T) in combinations(grp.items(), 2):
                assert not any(N[v] & T for v in R)
                P += len(R)*len(T)
                exact = sum(len(N[w]&R)*len(N[w]&T) for w in E)
                assert exact == len(R)*len(T)
                counts['actual_mixed_group_pairs'] += 1
                examples.setdefault('mixed_control', dict(n=len(G), min_degree=d,
                    max_degree=D, original_degree=k, edges=sorted(map(list,G.edges())),
                    types={str(r):sorted(R) for r,R in grp.items()}, E=sorted(E),
                    cross_pairs=exact))
            assert M*b <= 2*P <= e*D*(D-1)
            counts['actual_group_ledgers'] += 1
            minority = S-grp[r0]
            for v in minority:
                a = len(N[v]&E)
                assert m <= (D-1)*a
                counts['actual_minority_rows'] += 1
            assert sum(len(N[v]&E)*(len(N[v]&E)-1) for v in minority) <= e*(e-1)
            if b:
                counts['actual_mixed_profiles'] += 1

for G in nx.graph_atlas_g():
    graph_check(G)
for n in range(5,31):
    graph_check(nx.cycle_graph(n))
graph_check(nx.petersen_graph())
assert counts['actual_mixed_profiles'] > 0

# Integer profiles: exact worst first-budget minority and corresponding
# exterior-pair cap, not graph realizations.
for B in range(11):
    for C in range(1,21):
        for d in (16*(B+C+2),16*(B+C+2)+1,32*(B+C+2),64*(B+C+2)):
            for N in (d*d-B*d,d*d,d*d+B*d):
                D = (N-1)//(d-1)
                assert D <= d+B+2
                for e in sorted({0,1,C*d//4,C*d//2,3*C*d//4,C*d-1,C*d}):
                    M=N-e
                    assert D*(D-1)<=2*M
                    bmax=e*D*(D-1)//M
                    assert bmax<=2*e
                    m=M-bmax
                    a=(m+D-2)//(D-1)
                    assert a>=d-2*B-3*C-1
                    assert 2*a*(a-1)>=d*d
                    bnew=min(bmax,e*(e-1)//(a*(a-1)))
                    assert bnew<=2*C*C
                    counts['near_square_profiles']+=1
                    if bnew<bmax:
                        counts['strict_pair_improvements']+=1

# The fixed-offset midband has no bounded-order minimum-degree leave component.
for j in range(101):
    for C in range(1,21):
        B=2*j+1
        d0=max(4*(j+2)**2,16*(B+C+2),4*C*C+2)
        for d in (d0,d0+1,d0+2,2*d0):
            for eta in (0,1):
                N=(d+j)**2+(d+j)//2+eta
                L0=N-1-d*(d-1)
                assert d*d<=N<=d*d+B*d
                assert L0<(2*j+2)*(d-1)
                D=(N-1)//(d-1)
                assert D-d<=2*j+1
                assert L0-d*(D-d)>=d//2-1>=2*C*C
                counts['midband_profiles']+=1
print(json.dumps(dict(counts=dict(sorted(counts.items())),examples=examples),indent=2,sort_keys=True))
