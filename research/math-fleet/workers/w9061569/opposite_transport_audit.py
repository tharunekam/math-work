#!/usr/bin/env python3
"""Exact finite audit of opposite-pair transport and the positive-definite separators.
Requires networkx. No full saturated packing realization is claimed for local controls.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json, random
import networkx as nx

counts=Counter(); out=[]; rng=random.Random(55224)

def pair(x,y): return tuple(sorted((x,y)))
def choose2(x): return x*(x-1)//2

# Exact actual small-graph checks: any disjoint 2-clique leave packing in n=6.
for G in nx.graph_atlas_g():
    if len(G)!=6 or min(dict(G.degree()).values())<2: continue
    N={v:set(G[v]) for v in G}; L=nx.Graph();L.add_nodes_from(G)
    if any(len(N[u]&N[v])>1 for u,v in combinations(G,2)): continue
    L.add_edges_from((u,v) for u,v in combinations(G,2) if not N[u]&N[v])
    cells=[set(e) for e in L.edges if all(G.degree(v)==2 for v in e)]
    for T,U in combinations(cells,2):
        if T&U:continue
        C=T|U;H=set(G)-C; F=L.subgraph(C).copy();F.remove_edges_from([tuple(T),tuple(U)])
        counts['actual_small_packings']+=1
        for S in [T,U]:
            missing=set(G)-set.union(*(N[v] for v in S));assert len(missing)==2
            for v in C-S:
                leave_to_cell=len(set(L[v])&S)
                assert leave_to_cell==len(N[v]&missing)
                counts['actual_missing_cell_checks']+=1
                if leave_to_cell==2:counts['actual_double_missing']+=1
        for K in nx.connected_components(F):
            if len(K)==4 and all(F.degree(v)==2 for v in K):
                counts['actual_four_cycles']+=1
                assert False, 'a cross C4 would repeat a cell'

# Local genuine C4-free graph, not a full saturated graph realization.
G=nx.Graph(); G.add_nodes_from(range(10)); G.add_edges_from([(0,1),(2,3),(4,1),(5,0),(5,2),(5,8),(6,1),(6,3),(6,9),(7,0)])
N={v:set(G[v]) for v in G}
assert all(len(N[u]&N[v])<=1 for u,v in combinations(G,2))
K=set(range(4)); Fk=nx.cycle_graph(4); path=nx.path_graph([4,5,6,7]);
assert all(not N[u]&N[v] for u,v in list(Fk.edges)+list(path.edges))
assert N[0]&N[2]=={5} and N[1]&N[3]=={6}
B={v:N[v]&K for v in path}
assert [len(B[v]) for v in path]==[1,2,2,1]
for j in path:
    diff=[len(set(Fk[x])&B[j])-sum(x in B[w] for w in path[j]) for x in K]
    assert set(diff)<={0,1};assert sum(diff)==len(N[j]&{8,9})
    counts['local_binary_transport_checks']+=1

# Exhaustive path/cycle scalar recurrence profiles. A positive b=2 requires
# a mark; m=2 consumes both holes, hence no adjacent positive mark.
def profiles(n,cycle):
    for seq in product(range(3),repeat=n):
        twos=seq.count(2)
        if twos not in [1,2]:continue
        m=[2*v-(seq[i-1] if i or cycle else 0)-(seq[(i+1)%n] if i+1<n or cycle else 0) for i,v in enumerate(seq)]
        counts['scalar_profiles']+=1
        if not all(0<=a<=2 for a in m) or m.count(2)>1: continue
        if any((m[i]==2 and m[j]>0) or (m[j]==2 and m[i]>0) for i,j in [(i,i+1) for i in range(n-1)]+([(n-1,0)] if cycle else [])):continue
        counts['admissible_scalar_profiles']+=1
        assert not cycle
        if twos==1:
            assert seq==(1,2,1) and m==[0,2,0]
            counts['single_witness_requires_double_hole']+=1
        else:
            assert seq==(1,2,2,1) and m==[0,1,1,0]
            counts['two_witness_forced_P4']+=1
for n in range(1,11):
    profiles(n,False)
    if n>=3:profiles(n,True)

BASE=[((4,5,6,7),(0,0,1,1)),((2,3,6,7),(0,0,0,1)),((2,3,4,5),(0,1,1,0)),((1,3,5,7),(0,1,1,1)),((1,3,4,6),(0,0,1,1)),((1,2,5,6),(0,1,0,0)),((1,2,4,7),(0,0,0,0))]
base_blocks=[tuple(2*(p-1)+(b^t) for p,b in zip(ps,bs)) for ps,bs in BASE for t in [0,1]]
base_pairs=Counter(pair(i,j) for B in base_blocks for i,j in combinations(B,2))
assert base_pairs=={(i,j):1 for i,j in combinations(range(14),2) if i//2!=j//2}

def edge_cap(d,s):
    n=d*d+2;q,r=divmod(d*s,n)
    return ((d-1)*s+s*s-(n*q*q+(2*q+1)*r))//2

def compression(d):
    n=d*d+2
    for k in range(d+1):
        for b in range(d):
            for p in range(3):
                s=k*d+b+p
                if s>n//2 or (b and k==d):continue
                q,r=divmod(s,d)
                cap=q*choose2(d)+choose2(r)+q*(q+1 if r else q-1)
                assert cap==edge_cap(d,s)
                ext=k*(k-1)+p*k+choose2(p)+min(2*b,2*k+p)
                assert k*choose2(d)+choose2(b)+ext<=cap
                counts['packed_cut_profiles']+=1
        for j in range(d-k+1):
            for p in range(3):
                s=k*d+j+p
                if s>n//2:continue
                ext=k*(k-1)+p*k+choose2(p)+2*j
                ext=min(ext,choose2(s)-k*choose2(d))
                if p==0 and k==1 and j in (2,3):ext=min(ext,3*j//2)
                assert k*choose2(d)+ext<=edge_cap(d,s)
                counts['singleton_cut_profiles']+=1
    assert (d//2+1)*(d-1)>n//2 and d<2*(d-1)


def candidate(k):
    points=list(product(range(7),repeat=k)); lookup={p:i for i,p in enumerate(points)}; d=2*len(points);n=d*d+2
    lines=set()
    for a,b in combinations(points,2):
        line=tuple(sorted(lookup[tuple((x+t*(y-x))%7 for x,y in zip(a,b))] for t in range(7)))
        lines.add(line)
    blocks=[tuple(2*line[v//2]+v%2 for v in B) for line in sorted(lines) for B in base_blocks]
    pairs=Counter(pair(i,j) for B in blocks for i,j in combinations(B,2))
    assert pairs=={(i,j):1 for i,j in combinations(range(d),2) if i//2!=j//2}
    counts['exact_design_pairs']+=len(pairs)
    E=[set() for _ in range(n)]; used=[0]*d;cycles=[]; opposites=Counter();edges=Counter()
    def add(x,y):E[x].add(y);E[y].add(x)
    for B in blocks:
        for order in [(0,1,2,3),(0,1,3,2),(0,2,1,3)]:
            t=tuple(B[i] for i in order); V=tuple(i*d+used[i] for i in t)
            for i in t:used[i]+=1
            cycles.append(V)
            for x,y in zip(V,V[1:]+V[:1]): add(x,y)
            for i,j in zip(t,t[1:]+t[:1]):edges[pair(i,j)]+=1
            opposites[pair(t[0],t[2])]+=1;opposites[pair(t[1],t[3])]+=1
    assert used==[d-2]*d and opposites==pairs and edges=={p:2 for p in pairs}
    for i in range(d):
        for a in range(2):
            v=i*d+d-2+a;add(v,(i^1)*d+d-2+a);add(v,d*d+a)
    add(n-2,n-1)
    cross=Counter()
    for v in range(d*d):
        assert len(E[v])==2 and len({w//d if w<d*d else w for w in E[v]})==2
        for w in E[v]:
            if v<w<d*d:cross[pair(v//d,w//d)]+=1
    assert len(cross)==choose2(d) and set(cross.values())=={2}
    F=nx.Graph();F.add_nodes_from(range(d*d));F.add_edges_from((v,w) for v in range(d*d) for w in E[v] if w<d*d)
    comps=Counter(map(len,nx.connected_components(F)))
    assert comps=={4:d*(d-2)//4,2:d} and comps[4]>2*d
    for z in [n-2,n-1]:assert len(E[z])==d+1 and len({v//d for v in E[z] if v<d*d})==d
    # Exact rational Schur certificate on full basis for d=14; sampled basis for d=98.
    alpha=Q(d*d-2,d*(d*d-4));beta=Q(1,d*d-4);gamma=Q(2,d*(d*d-4))
    assert d*alpha-2*beta==1 and d*beta-alpha-gamma==0 and d*gamma-2*beta==0
    assert Q(d-2)-Q(d,d-1)>0
    gapminus=Q(2,d*(d+1)*(d+2));gapplus=Q(6,(d-2)*(d-1)*(d+2))
    def verify(x,y,lam):
        s=sum(y)
        for v in range(n):
            assert d*y[v]-sum(y[w] for w in E[v])-(y[v] if v>=d*d else 0)+s==(x[v//d] if v<d*d else 0)
        assert [sum(y[i*d:(i+1)*d]) for i in range(d)]==[lam*u for u in x]
        counts['exact_inverse_vectors']+=1
    verify([Q(1)]*d,[Q(1,(d-1)*(d-2)) if v%d<d-2 else Q(0) for v in range(d*d)]+[Q(-1,d-1)]*2,Q(1,d-1))
    tests=[]
    for i in range(0,d,2):
        x=[Q(0)]*d;x[i]=1;x[i+1]=-1;tests.append((x,-1))
    for i in range(2,d,2):
        x=[Q(0)]*d;x[i]=x[i+1]=1;x[0]=x[1]=-1;tests.append((x,1))
    if d>14:tests=tests[:5]+tests[-5:]
    for x,sgn in tests:
        assert sum(x)==0 and all(x[i^1]==sgn*x[i] for i in range(d))
        y=[Q(0)]*n
        for V in cycles:
            for j,v in enumerate(V):y[v]=alpha*x[v//d]+beta*(x[V[(j-1)%4]//d]+x[V[(j+1)%4]//d])+gamma*x[V[(j+2)%4]//d]
        for i in range(d):
            for a in range(2):y[i*d+d-2+a]=Q(d*x[i]+x[i^1],d*d-1)
        lam=1-(gapminus if sgn==-1 else gapplus)
        assert 0<lam<1
        verify(x,y,lam)
    for _ in range(100):
        s=rng.randint(0,n//2);S=set(rng.sample(range(n),s)); sizes=Counter(v//d for v in S if v<d*d)
        e=sum(choose2(a) for a in sizes.values())+sum(len(E[v]&S) for v in S)//2
        assert e<=edge_cap(d,s);counts['prescribed_cut_samples']+=1
    out.append(dict(d=d,N=n,blocks=len(blocks),four_cycles=comps[4],two_vertex_paths=comps[2],four_vertex_paths=0,maximum_marks=2*d,positive_definite=True,minus_gap=str(gapminus),plus_gap=str(gapplus)))

for d in (14,98,686):compression(d)
for k in (1,2):candidate(k)
print(json.dumps(dict(counts=dict(sorted(counts.items())),candidates=out),indent=2,sort_keys=True))
