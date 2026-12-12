#!/usr/bin/env python3
"""Exact audit: homogeneous leave spectral localization and twin support.
Requires networkx and sympy. Prescribed separating leaves are not realizations.
"""
from collections import Counter, defaultdict
from itertools import combinations
import json
import networkx as nx
import sympy as sp

C=Counter(); examples={}
def check(G):
    G=nx.convert_node_labels_to_integers(G)
    n=len(G)
    if not n: return
    neigh=[set(G[v]) for v in range(n)]; deg=list(map(len,neigh))
    if min(deg)<1 or any(len(neigh[i]&neigh[j])>1 for i,j in combinations(range(n),2)): return
    C['actual_graphs']+=1
    A=sp.Matrix(n,n,lambda i,j:int(j in neigh[i]))
    L=nx.Graph(); L.add_nodes_from(range(n)); L.add_edges_from((i,j) for i,j in combinations(range(n),2) if not neigh[i]&neigh[j])
    comps=defaultdict(list)
    for K in nx.connected_components(L):
        K=sorted(K)
        if len({deg[i] for i in K})==1: comps[deg[K[0]]].append(K)
    for d,fam in comps.items():
        S=set().union(*map(set,fam)); E=set(G)-S
        matrices=[sp.Matrix(len(K),len(K),lambda i,j:int(L.has_edge(K[i],K[j]))) for K in fam]
        for lam in (-2,-1,0,1,2):
            if d-1-lam<0: continue
            indices=[a for a,M in enumerate(matrices) if (M-lam*sp.eye(M.rows)).det()==0]
            if not indices: continue
            T=sorted(set().union(*(set(fam[a]) for a in indices))); U=set(T)|E
            t=len(T); u=len(U)
            LT=sp.Matrix(t,t,lambda i,j:int(L.has_edge(T[i],T[j])))
            vs=(LT-lam*sp.eye(t)).col_join(sp.ones(1,t)).nullspace()
            if not vs: continue
            W=sp.Matrix.hstack(*vs); m=W.cols
            V=A[:,T]*W
            assert all(V[j,k]==0 for j in set(G)-U for k in range(m))
            assert V.T*V==(d-1-lam)*(W.T*W)
            e=sum(len(neigh[i]&U) for i in T)
            assert (d-1-lam)*m<=e
            assert e*e<=u*(t*(t-1)+e)
            z=(d-1-lam)*m
            assert z*z<=u*(t*(t-1)+z)
            C['spectral_ledgers']+=1
            if lam: C['nonzero_eigenvalue_ledgers']+=1
            if set(G)-U:
                C['strict_localization_ledgers']+=1
                if z>0: examples.setdefault('spectral',dict(edges=sorted(map(list,G.edges())),d=d,lam=lam,T=T,E=sorted(E),m=m,z=z))
        for lam in (0,-1):
            prefix='' if lam==0 else 'true_'
            zero_indices=[a for a,M in enumerate(matrices) if (M-lam*sp.eye(M.rows)).det()==0]
            Z=set().union(*(set(fam[a]) for a in zero_indices)); U=Z|E
            twins=defaultdict(list)
            for v in S:
                signature=set(L[v])
                if lam==-1: signature.add(v)
                twins[tuple(sorted(signature))].append(v)
            T=set().union(*(set(K) for K in twins.values() if len(K)>=2))
            if not T: continue
            assert T<=Z
            for K in twins.values():
                if len(K)<2: continue
                for i,j in combinations(K,2):
                    assert neigh[i]-U==neigh[j]-U
                    assert len(neigh[i]-U)<=1
                    C[prefix+'twin_pairs']+=1
                    if neigh[i]-U:
                        C[prefix+'positive_outside_twin_pairs']+=1
                        examples.setdefault(prefix+'positive_outside',dict(edges=sorted(map(list,G.edges())),d=d,pair=[i,j],Z=sorted(Z),E=sorted(E),outside=sorted(neigh[i]-U)))
            t=len(T); u=len(U); e=sum(len(neigh[i]&U) for i in T)
            assert all(len(neigh[i]&U)>=d-1 for i in T)
            assert t*(d-1)<=e
            assert e*e<=u*(t*(t-1)+e)
            assert t*(d-1)**2<=u*(t+d-2)
            C[prefix+'twin_capacity_ledgers']+=1
            if S-Z: C[prefix+'mixed_spectral_support']+=1
            if d>=2 and t*(d-1)**2==u*(t+d-2): C[prefix+'sharp_twin_bounds']+=1
            if lam==0:
                for a in zero_indices:
                    K=fam[a]; B=L.subgraph(K)
                    if len(K)>1 and nx.is_bipartite(B):
                        X,Y=nx.bipartite.sets(B)
                        if min(len(X),len(Y))>=2 and B.number_of_edges()==len(X)*len(Y):
                            C['complete_bipartite_controls']+=1
                            if S-Z: C['mixed_bipartite_controls']+=1

for G in nx.graph_atlas_g(): check(G)
for n in range(5,16): check(nx.cycle_graph(n))
check(nx.petersen_graph())
for edges in (
 [(0,4),(0,7),(1,5),(1,6),(2,6),(2,7),(3,4),(3,5),(4,5),(4,7),(6,7)],
 [(0,1),(0,2),(0,4),(1,4),(2,3),(2,5),(2,6),(2,7),(3,5),(6,7)],
 [(0,3),(0,7),(1,7),(1,8),(2,4),(2,5),(2,6),(2,7),(3,7),(4,7),(5,6),(7,8)],
): check(nx.Graph(edges))
# Near-square midband arithmetic (no assertion of realization).
for j in range(101):
    d0=max(16,4*(j+2)**2)
    for d in (d0,d0+1,2*d0,10*d0):
        for eta in (0,1):
            N=(d+j)**2+(d+j)//2+eta
            D=(N-1)//(d-1)
            assert D<=d+2*j+1
            lmin=N-1-d*(D-1)
            assert lmin>=d//2-1
            t=2*(d//2-1)
            assert t>=d-3
            assert 3*t*(d-1)**2>=d*d*(t+d-2)
            C['midband_profiles']+=1
# Explicit regular prescribed family below d^2. W103 rounded cuts pass via
# clique bound for q=0, PSD-centered lower bound for N/d <= s <= N/2.
for r in range(7,1002,2):
    d=2*r; k=(r-5)//2; t=2*r*k; N=d*(d-1)+r+1
    assert N==t+(3*r+1)*(r+1)
    assert d-1-r>0
    assert 4*(d-1-r)*(d-1)>=d*d # centered lower bound >= N/4
    assert t<(d-1)*(d-2)+1
    assert t*(d-1)**2>t*(t+d-2)
    C['separator_parameters']+=1
    if r<=31:
        for s in range(N//2+1):
            q,b=divmod(d*s,N)
            if not q:
                assert (d-1)*s+s*s-s*(s-1)>=d*s
            else:
                assert (d-1-r)*s*(N-s)>=b*(N-b)
            C['all_size_cut_checks']+=1
assert C['twin_pairs']>0 and C['complete_bipartite_controls']>0
print(json.dumps(dict(counts=dict(C),examples=examples),sort_keys=True,indent=2))
