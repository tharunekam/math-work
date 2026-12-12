#!/usr/bin/env python3
"""Exact graph and arithmetic checks; no synthetic profile is a graph realization."""
from collections import Counter,defaultdict
from itertools import combinations
import json
import networkx as nx

Cts=Counter(); examples={}

def audit(G):
    if not G:return
    N={v:set(G[v]) for v in G}; d=min(map(len,N.values()))
    if d<2 or any(len(N[u]&N[v])>1 for u,v in combinations(G,2)):return
    Cts['graphs']+=1
    L=nx.Graph();L.add_nodes_from(G);L.add_edges_from((u,v) for u,v in combinations(G,2) if not N[u]&N[v])
    V=[v for v in G if len(N[v])==d]
    cells_all=[set(T) for k in range(1,min(d+1,len(V))+1) for T in combinations(V,k) if all(L.has_edge(u,v) for u,v in combinations(T,2))]
    for cells in combinations(cells_all,d):
        covered=set().union(*cells)
        if len(covered)!=sum(map(len,cells)):continue
        holes=set(G)-covered; dirty={v for v in covered if N[v]&holes}; clean=covered-dirty
        F=L.subgraph(covered).copy()
        for T in cells:F.remove_edges_from(combinations(T,2))
        label={v:i for i,T in enumerate(cells) for v in T}; cell_max=max(map(len,cells))
        Klist=[]
        for K in nx.connected_components(F):
            rr={F.degree(v) for v in K}
            if not K&dirty and len(rr)==1:Klist.append((next(iter(rr)),K))
        Cts['markings']+=1
        if not Klist:continue
        # All regular clean components; also omit one to test arbitrary subfamilies.
        families=[Klist]+[Klist[:i]+Klist[i+1:] for i in range(len(Klist)) if len(Klist)>1]
        for fam in families:
            groups=defaultdict(set)
            for r,K in fam:groups[r]|=K
            S=set().union(*groups.values()); E=covered-S; M=len(S); e=len(E)
            r0=max(groups,key=lambda r:len(groups[r])); major=groups[r0]; b=M-len(major)
            P=Z=0
            for (r,R),(t,T) in combinations(groups.items(),2):
                assert not any(N[v]&T for v in R)
                P+=len(R)*len(T)
                z=sum(label[v]==label[w] for v in R for w in T); Z+=z
                count=sum(len(N[v]&R)*len(N[v]&T) for v in E)
                assert count==len(R)*len(T)-z
                Cts['mixed_exact_pairs']+=1
                if count:Cts['positive_mixed_codegree']+=1
            assert M*b<=2*P and Z<=(cell_max-1)*b
            assert 2*(P-Z)<=e*d*(d-1)
            assert (M-2*(cell_max-1))*b<=e*d*(d-1)
            Cts['family_ledgers']+=1
            if b:
                Cts['mixed_families']+=1
                examples.setdefault('genuine_mixed',dict(n=len(G),d=d,cells=[sorted(T) for T in cells],groups={str(r):sorted(T) for r,T in groups.items()},exceptional=sorted(E),edges=sorted(map(list,G.edges()))))
            minority=S-major
            for v in minority:
                a=len(N[v]&E); z=sum(label[w]==label[v] for w in major)
                assert len(major)-z <= (d-1)*a
                Cts['minority_exterior_rows']+=1
            pair_use=sum(len(N[v]&E)*(len(N[v]&E)-1) for v in minority)
            assert pair_use<=e*(e-1)
            # Clean clique component subtype: exact label-intersection congruence.
            for s in sorted({len(K) for r,K in fam if r==len(K)-1 and len(K)>1}):
                ks=[K for r,K in fam if len(K)==s and r==s-1]
                U=set().union(*ks); O=covered-U
                for K in ks:
                    counts={len(N[v]&O) for v in K}
                    assert len(counts)==1
                    Cts['clique_uniform_exterior']+=1
                for K,J in combinations(ks,2):
                    labels_K={label[v] for v in K};labels_J={label[v] for v in J}
                    assert len(labels_K)==len(labels_J)==s
                    t=len(labels_K&labels_J)
                    q=sum(bool(N[next(iter(K))]&W) and bool(N[next(iter(J))]&W) for W in ks)
                    z=sum(bool(N[w]&K) and bool(N[w]&J) for w in O)
                    assert s*q+z==s*s-t
                    if 0<t<s:assert z>=s-t;Cts['partial_clique_intersection']+=1
                    Cts['clique_pair_ledgers']+=1
            if all(len(T)==d for T in cells):
                h=len(holes)
                for v in covered:
                    assert h-F.degree(v)==sum(len(N[w])-d for w in N[v]&holes)+len(set(L[v])&holes)
                deficit=sum(h-F.degree(v) for v in covered)
                assert deficit==h*(d+h-1)+sum((len(N[w])-d)*(1+len(N[w])-d-2*len(N[w]&holes)) for w in holes)-2*L.subgraph(holes).number_of_edges()
                assert 0<=deficit<=h*(d+h-1)
                Cts['saturated_deficit_ledgers']+=1
                if any(len(N[w])>d for w in holes):Cts['irregular_hole_controls']+=1

for G in nx.graph_atlas_g():audit(G)
for n in range(8,13):audit(nx.cycle_graph(n))
audit(nx.petersen_graph())
audit(nx.Graph([(0,4),(0,5),(0,8),(1,3),(1,6),(1,7),(2,4),(2,7),(2,9),(3,6),(3,9),(4,7),(5,6),(5,8),(8,9)]))
# Arithmetic tests sample every exterior size for several threshold degrees;
# they are necessary scalar profiles, not graph realizations.
for c in range(1,21):
    for d in [16*(c+1),16*(c+1)+1,32*(c+1),64*(c+1)]:
        for e in range(c*d+1):
            M=d*d-e; den=M-2*(d-1)
            assert 2*den>=d*d
            bmax=e*d*(d-1)//den
            assert bmax<=2*e
            m=M-bmax
            amin=max(0,(m-(d-1)+(d-2))//(d-1))
            assert amin>=d-4*c and 2*amin*(amin-1)>=d*d
            newmax=min(bmax,e*(e-1)//(amin*(amin-1)))
            assert newmax<=2*c*c
            Cts['scalar_threshold_profiles']+=1
            if bmax>newmax:Cts['strict_scalar_improvements']+=1
        # A deliberately mixed profile at the largest allowed exceptional size.
        e=c*d; M=d*d-e
        b=min(M//2,e//2)
        if b>2*c*c:
            assert (M-2*(d-1))*b<=e*d*(d-1)
            assert b*(d-4*c)*(d-4*c-1)>e*(e-1)
            Cts['separating_scalar_profiles']+=1
print(json.dumps(dict(counts=dict(sorted(Cts.items())),examples=examples),indent=2,sort_keys=True))
