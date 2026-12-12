#!/usr/bin/env python3
"""Exact local and component-accounting checks for the large-degree two-hole exclusion.
Local patterns are not claimed to extend to saturated packings.
"""
from collections import Counter
from itertools import combinations, product
import json
import networkx as nx

count=Counter(); controls=[]
def pair(i,j):return tuple(sorted((i,j)))
def admissible(n,cycle,clean):
    F=[{(i-1)%n,(i+1)%n} if cycle else {j for j in (i-1,i+1) if 0<=j<n} for i in range(n)]
    edges=list(combinations(range(n),2)); f_edges=[p for p in edges if p[1] in F[p[0]]]; free=[p for p in edges if p not in f_edges]
    good=0
    for bits in product((0,1),repeat=len(f_edges)):
        selected={e for e,b in zip(f_edges,bits) if b}
        if any(sum(pair(i,j) in selected for j in F[i])!=1 for i in clean):continue
        for rest in product((0,1),repeat=len(free)):
            count['local_binary_restrictions']+=1
            A=[0]*n
            for i,j in selected|{e for e,b in zip(free,rest) if b}:A[i]|=1<<j;A[j]|=1<<i
            if any((A[i]&A[j]).bit_count()>(0 if j in F[i] else 1) for i,j in edges):continue
            if any(sum(A[i]>>w&1 for w in F[j])!=sum(A[j]>>w&1 for w in F[i]) for i,j in combinations(clean,2)):continue
            good+=1
    return good

for n in range(3,7):
    g=admissible(n,False,{0,1,2});assert g==0
    controls.append(dict(shape='P'+str(n),clean=[0,1,2],admissible=g))
for n,cycle,clean in [(7,False,set(range(1,6))),(6,True,set(range(1,6)))]:
    g=admissible(n,cycle,clean);assert g==0
    controls.append(dict(shape=('C' if cycle else 'P')+str(n),clean=sorted(clean),admissible=g))
for n,cycle,clean in [(2,False,{0,1}),(4,True,set(range(4))),(5,False,{0,1,3,4}),(6,False,{1,2,3,4})]:
    g=admissible(n,cycle,clean);assert g>0
    controls.append(dict(shape=('C' if cycle else 'P')+str(n),clean=sorted(clean),admissible=g))
# Exhaust actual two-hole degree-two packings with covered regularity.
for G in nx.graph_atlas_g():
    if len(G)!=6 or min(dict(G.degree()).values())<2:continue
    N={v:set(G[v]) for v in G}
    if any(len(N[u]&N[v])>1 for u,v in combinations(G,2)):continue
    L=nx.Graph();L.add_nodes_from(G);L.add_edges_from((u,v) for u,v in combinations(G,2) if not N[u]&N[v])
    cells=[set(e) for e in L.edges if all(G.degree(v)==2 for v in e)]
    for T,U in combinations(cells,2):
        if T&U:continue
        C=T|U;H=set(G)-C;X={v for v in C if N[v]&H}
        F=L.subgraph(C).copy();F.remove_edges_from([tuple(T),tuple(U)])
        assert max(dict(F.degree()).values())<=2
        c=p0=p=0
        for K in nx.connected_components(F):
            cycle=all(F.degree(v)==2 for v in K); x=len(K&X)
            if not cycle:p+=1
            if not x:
                if cycle:assert len(K)==4;c+=1
                else:assert len(K)==2;p0+=1
                count['actual_clean_components']+=1
            else:
                assert len(K)<=5*x;count['actual_dirty_components']+=1
        l=int(L.has_edge(*H));assert p==3-l
        assert 4+4*c<=5*len(X)+2*p<=24
        count['actual_two_hole_packings']+=1
        count['actual_clean_P2']+=p0
        count['actual_clean_C4']+=c
# Exhaust possible aggregate ledgers at d<=36. These are arithmetic profiles,
# not claimed graph realizations. At d=12 only the exact equality profile survives.
survivors={}
for d in range(4,37,2):
    good=0
    for l in (0,1):
        p=d+1-l
        for x in range(2*d+l): # x<=2d when l=1; x<=2d-1 otherwise
            for c in range(p+1):
                for p0 in range(p-c+1):
                    rest=d*d-8*c-2*p0
                    count['arithmetic_profiles']+=1
                    if rest<0 or 2*c>x or rest>5*(x-2*c):continue
                    assert d*d+4*c<=5*x+2*p<=12*d
                    assert d<=12
                    if d==12:assert (c,l,x,p0,p,rest)==(0,1,24,12,12,120)
                    good+=1
    survivors[str(d)]=good
assert survivors['12']==1 and all(survivors[str(d)]==0 for d in range(14,37,2))
print(json.dumps(dict(counts=dict(sorted(count.items())),local_controls=controls,arithmetic_survivors=survivors),indent=2,sort_keys=True))
