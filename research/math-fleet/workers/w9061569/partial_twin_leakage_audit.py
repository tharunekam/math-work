"""Exact regression for partial true-twin contrast leakage (G23).
Requires networkx, numpy, sympy. No floating-point rank tests.
"""
import itertools as it
import json
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp

counts=Counter()
examples={}

def rank(x):
    return sp.Matrix(x.tolist()).rank() if x.size else 0

def check_graph(G):
    n=len(G)
    if n<2: return
    A=nx.to_numpy_array(G,nodelist=range(n),dtype=np.int64)
    P=A@A
    if np.max(P-np.diag(np.diag(P)))>1: return
    g=A.sum(axis=1); d=int(min(g))
    if d<1:return
    L=np.ones((n,n),dtype=np.int64)-np.eye(n,dtype=np.int64)-(P-np.diag(g))
    closed=L+np.eye(n,dtype=np.int64)
    classes={}
    for i in range(n):
        if g[i]==d: classes.setdefault(tuple(closed[i]),[]).append(i)
    pairs=[(v[j],v[j+1]) for v in classes.values() for j in range(0,len(v)-1,2)]
    if not pairs:return
    counts['graphs']+=1
    counts['irregular_graphs']+=int(len(set(g))>1)
    # Deterministic matching within each equivalence class. Test all subsets for <=8 pairs.
    if len(pairs)<=8:
        subsets=it.chain.from_iterable(it.combinations(pairs,r) for r in range(1,len(pairs)+1))
    else:
        subsets=[tuple(pairs),tuple(pairs[:-1]),tuple(pairs[:1]),tuple(pairs[:-2]),tuple(pairs[:-3])]
    for sel in subsets:
        r=len(sel); E=sorted(set(range(n))-set(it.chain.from_iterable(sel))); e=len(E)
        Z=np.zeros((n,r),dtype=np.int64); U=np.zeros((n,r+e),dtype=np.int64)
        for i,(a,b) in enumerate(sel): Z[a,i]=1;Z[b,i]=-1;U[a,i]=U[b,i]=1
        for j,x in enumerate(E,r):U[x,j]=1
        assert np.array_equal(P@Z,d*Z)
        C2=Z.T@A@Z; D0=U.T@A@Z # D0 rescales orthonormal leakage rows
        h=rank(D0)
        H=np.array([[L[a,c] if i!=j else 0 for j,(c,_) in enumerate(sel)] for i,(a,_) in enumerate(sel)],dtype=np.int64)
        M=np.ones((r,r),dtype=np.int64)-np.eye(r,dtype=np.int64)-H
        assert np.array_equal((U.T@(P-d*np.eye(n,dtype=np.int64))@U)[:r,:r],4*M)
        assert h<=e+r-rank(M)
        # Orthonormal block identity multiplied by four; E row scaling differs.
        assert np.array_equal(C2@C2+D0[:r].T@D0[:r]+2*D0[r:].T@D0[r:],4*d*np.eye(r,dtype=np.int64))
        assert np.all(np.diag(D0[:r])==0)
        assert np.array_equal(D0[:r]!=0,D0[:r].T!=0)
        single_blocks=int(np.count_nonzero(D0[:r]))//2
        exceptional_edges=int(np.count_nonzero(D0[r:]))
        defective_fibers=int(np.count_nonzero(np.any(D0,axis=0)))
        assert single_blocks+exceptional_edges<=2*d*h
        assert 2*defective_fibers<=2*single_blocks+exceptional_edges
        counts['positive_capacity_controls']+=int(single_blocks+exceptional_edges>0)
        counts['sharp_capacity_controls']+=int(h>0 and single_blocks+exceptional_edges==2*d*h)
        internal=-int(np.trace(C2))//2
        counts['selections']+=1;counts['nonzero_leakage']+=int(h>0)
        counts['single_block_controls']+=int(np.any(D0[:r]))
        import math
        if math.isqrt(d)**2!=d:
            assert (r-h)%2==0 and internal**2<=h*h*d
            counts['nonsquare_selections']+=1
        if h==1:
            counts['rank_one']+=1
            assert not np.any(D0[:r])
            cols=np.flatnonzero(np.any(D0,axis=0)); f=len(cols)
            B=D0[r:,cols]; v=B[:,0]; support=np.flatnonzero(v); b=len(support)//2
            assert b>0 and v.sum()==0 and len(support)==2*b
            assert all(np.array_equal(B[:,j],v) or np.array_equal(B[:,j],-v) for j in range(f))
            if f==1:
                counts['rank_one_single_column']+=1
                assert e>=2*(d-1)
            else:
                counts['rank_one_multi_column']+=1
                assert b==1
                x,y=[E[j] for j in support]
                zz=np.eye(n,dtype=np.int64)[:,x]-np.eye(n,dtype=np.int64)[:,y]
                assert np.array_equal(P@zz,d*zz)
                eps=int(P[x,y]); assert g[x]==g[y]==d+eps
                if eps==0:assert np.array_equal(closed[x],closed[y])
                else:assert np.array_equal(L[x],L[y])
                for z in set(E)-{x,y}: assert A[z,list(it.chain.from_iterable(sel))].sum()==0
                if e<=d: assert e==2 and eps==0
                key='rank_one_false_twins' if eps else 'rank_one_true_twins'
                counts[key]+=1
                examples.setdefault(key,{'n':n,'d':d,'pairs':sel,'exceptional':E,'leakage_rank':h,'edges':sorted(map(list,G.edges()))})
            w=np.zeros(r,dtype=np.int64)
            w[cols]=[1 if np.array_equal(B[:,j],v) else -1 for j in range(f)]
            cw=C2@w
            c=int(cw[cols[0]])//2
            assert np.array_equal(cw,2*c*w) and d==c*c+b*f
            if math.isqrt(d)**2!=d:
                assert c==-internal
            examples.setdefault('rank_one',{'n':n,'d':d,'pairs':sel,'exceptional':E,'leakage_rank':h,'edges':sorted(map(list,G.edges()))})
        maximal=len(sel)==len(pairs)
        if maximal and d>=3 and e<=d:
            assert h!=1
            counts['small_exception_maximal']+=1
            if math.isqrt(d)**2!=d and r%2:
                assert h>=3 and (r-rank(M))+e>=3
                counts['odd_pair_maximal']+=1

for G in nx.graph_atlas_g(): check_graph(nx.convert_node_labels_to_integers(G))
for n in range(3,33): check_graph(nx.cycle_graph(n))
# Explicit genuine projective plane incidence graphs, prime orders.
for p in [2,3,5]:
    pts=[(1,a,b) for a in range(p) for b in range(p)]+[(0,1,a) for a in range(p)]+[(0,0,1)]
    G=nx.Graph(); G.add_nodes_from(range(2*len(pts)))
    for i,x in enumerate(pts):
        for j,y in enumerate(pts):
            if sum(a*b for a,b in zip(x,y))%p==0:G.add_edge(i,len(pts)+j)
    check_graph(G)
# A signed cube lift: the coordinate flips anticommute, so every base
# two-path pair lifts to opposite endpoints. The lift is C4-free.
def signed_cube_lift(d):
    G=nx.Graph(); G.add_nodes_from(range(2**(d+1)))
    for v in range(2**d):
        for i in range(d):
            u=v^(1<<i); sign=(v&((1<<i)-1)).bit_count()%2
            for b in range(2):G.add_edge(2*v+b,2*u+(b^sign))
    return G
for d0 in [2,3,4,5]:
    G=signed_cube_lift(d0)
    check_graph(G)
# A rank-one true-twin pair selection can have a higher-degree false-twin
# exception pair: add a new vertex adjacent to both endpoints of a fiber.
G=signed_cube_lift(2);G.add_edges_from([(8,6),(8,7)]);check_graph(G)
# Pair different original matching edges deliberately to exercise single blocks.
G=nx.Graph();G.add_edges_from([(0,2),(1,4),(3,5)]);check_graph(G)
# Small higher-degree graphs constructed greedily.
import random
for seed in range(400):
    rng=random.Random(seed); n=8+seed%13
    G=nx.Graph();G.add_nodes_from(range(n));edges=list(it.combinations(range(n),2));rng.shuffle(edges)
    for a,b in edges:
        if rng.randrange(4)==0:continue
        if not any(y in G[b] for x in G[a] for y in G[x] if y!=a):G.add_edge(a,b)
    check_graph(G)
assert counts['rank_one'] and counts['rank_one_multi_column'] and counts['rank_one_true_twins'] and counts['rank_one_false_twins'] and counts['single_block_controls']
print(json.dumps({'counts':dict(sorted(counts.items())), 'examples':examples},sort_keys=True,indent=2))
