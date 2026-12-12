#!/usr/bin/env python3
"""Exact tests of clean component transport. Synthetic local tests do not
claim global graph realizability. Requires networkx."""
from collections import Counter
from itertools import combinations,product
import json
import networkx as nx

counts=Counter(); examples={}
def audit_graph(G):
    if not len(G):return
    N={v:set(G[v]) for v in G}; d=min(map(len,N.values()))
    if d<2 or any(len(N[u]&N[v])>1 for u,v in combinations(G,2)):return
    counts['actual_graphs']+=1
    L=nx.Graph(); L.add_nodes_from(G); L.add_edges_from((u,v) for u,v in combinations(G,2) if not N[u]&N[v])
    V=[v for v in G if len(N[v])==d]
    # Also test unequal or undersized cells; the commutator does not need equal size.
    cliques=[set(T) for k in range(1,d+1) for T in combinations(V,k) if all(L.has_edge(u,v) for u,v in combinations(T,2))]
    for cells in combinations(cliques,d):
        C=set().union(*cells)
        if len(C)!=sum(map(len,cells)):continue
        H=set(G)-C; X={v for v in C if N[v]&H}; clean=C-X
        F=L.subgraph(C).copy()
        for T in cells:F.remove_edges_from(combinations(T,2))
        counts['actual_markings']+=1
        for i,j in combinations(clean,2):
            assert len(N[i]&set(F[j]))==len(N[j]&set(F[i]))
            counts['actual_clean_pair_commutators']+=1
        Ks=[]
        for K in nx.connected_components(F):
            if K&X:continue
            rs={F.degree(v) for v in K}
            if len(rs)!=1:continue
            r=rs.pop(); counts['actual_clean_regular_components']+=1
            b={v:len(N[v]&K) for v in C}
            for v in clean:
                assert r*b[v]==sum(b[w] for w in F[v]);counts['actual_transport_rows']+=1
                if b[v]:counts['actual_positive_transport_rows']+=1
            if len(K)!=2:continue
            Ks.append(K)
            counts['actual_clean_P2']+=1
            for J in nx.connected_components(F.subgraph(clean)):
                if len(J)<3:continue
                forbidden=J|{v for u in J for v in F[u]}
                assert not any(b[v] for v in forbidden)
                counts['actual_large_clean_component_exclusions']+=1
                examples.setdefault('actual_P2_and_large_clean_component',dict(n=len(G),d=d,cells=[sorted(T) for T in cells],K=sorted(K),J=sorted(J)))
        if Ks:
            S=set().union(*Ks); Y=set().union(*(N[v] for v in S))
            for q in range(1,len(Ks)+1):
                assert len(Y)>=2*q*(d-q+1);counts['actual_union_lower_bounds']+=1
            examples.setdefault('actual_clean_P2',dict(n=len(G),d=d,cells=[sorted(T) for T in cells],K=sorted(Ks[0]),Y=sorted(Y)))
            if len(G)==d*d+2 and d%2==0 and all(len(T)==d for T in cells) and max(dict(F.degree()).values())<=2:
                comps=list(nx.connected_components(F)); p=sum(not all(F.degree(v)==2 for v in K) for K in comps)
                c=sum(len(K)==4 and all(F.degree(v)==2 for v in K) and not K&X for K in comps)
                assert len(Y)<=5*len(X)-d*d+4*p-2*c;counts['actual_two_hole_union_bounds']+=1
for G in nx.graph_atlas_g():audit_graph(G)
audit_graph(nx.Graph([(0,4),(0,5),(0,8),(1,3),(1,6),(1,7),(2,4),(2,7),(2,9),(3,6),(3,9),(4,7),(5,6),(5,8),(8,9)]))
audit_graph(nx.petersen_graph())
# Scalar triple: all values 0..6 (not only binary).
for p,a,b,c,q in product(range(7),repeat=5):
    if a==p+b and b==a+c and c==b+q:
        assert not any((p,a,b,c,q));counts['nonnegative_triple_feasible']+=1
    counts['nonnegative_triple_profiles']+=1
# Dirty path/cycle local recurrence. Union of the support of every binary
# feasible row is the exact accessible set for this relaxation.
for n in range(1,10):
    for cycle in (False,True):
        if cycle and n<3:continue
        F=[{(v-1)%n,(v+1)%n} if cycle else {u for u in (v-1,v+1) if 0<=u<n} for v in range(n)]
        for marks in product((0,1),repeat=n):
            x=sum(marks)
            if not x:continue
            clean=[v for v in range(n) if not marks[v]]
            G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from((u,v) for u in range(n) for v in F[u])
            runs=list(nx.connected_components(G.subgraph(clean)))
            if any(len(K)>4 or (not cycle and (0 in K or n-1 in K) and len(K)>2) for K in runs):continue
            delta=5*x-n
            assert delta>=0
            allowed=0
            for b in product((0,1),repeat=n):
                if any(b[v]!=sum(b[w] for w in F[v]) for v in clean):continue
                counts['feasible_local_binary_rows']+=1
                allowed |= sum(1<<v for v in range(n) if b[v])
                for K in runs:
                    if len(K)>=3:
                        assert not any(b[v] for v in K|{w for v in K for w in F[v]})
                        counts['local_large_run_exclusions']+=1
            assert allowed.bit_count()<=delta+(0 if cycle else 4)
            counts['dirty_component_union_caps']+=1
            if allowed:counts['positive_dirty_union_controls']+=1
            if allowed.bit_count()==delta+(0 if cycle else 4):counts['tight_dirty_union_controls']+=1
# Previous aggregate ledger plus new union capacity on all arithmetic profiles.
survivors={}
for d in range(4,15,2):
    old=new=0; maxp=0
    for l in (0,1):
        p=d+1-l
        for x in range(2*d+l):
            for c in range(p+1):
                for p0 in range(p-c+1):
                    rest=d*d-8*c-2*p0
                    if rest<0 or 2*c>x or rest>5*(x-2*c):continue
                    old+=1
                    cap=5*x-d*d+4*p-2*c
                    if p0 and max(2*q*(d-q+1) for q in range(1,p0+1))>cap:continue
                    new+=1;maxp=max(maxp,p0)
    survivors[str(d)]=dict(old=old,new=new,max_clean_P2=maxp)
assert survivors['12']['old']==1 and survivors['12']['new']==0
assert survivors['10']['max_clean_P2']<=2
print(json.dumps(dict(counts=dict(sorted(counts.items())),examples=examples,arithmetic_survivors=survivors),indent=2,sort_keys=True))
