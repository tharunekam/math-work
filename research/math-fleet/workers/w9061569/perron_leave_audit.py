#!/usr/bin/env python3
"""Exact graph and integer-profile regression of Perron leave transport.
Algebraic radii are exact SymPy real roots, not floating approximations.
Arithmetic profiles are not assertions of graph realizability.
"""
import json
from collections import Counter, defaultdict
from itertools import combinations
from functools import lru_cache
from math import isqrt, gcd, lcm
import networkx as nx
import sympy as sp

counts = Counter()
examples = {}

@lru_cache(None)
def radius_and_vector(rows):
    n = len(rows)
    L = sp.Matrix(n,n,lambda i,j:rows[i][j])
    r = L.charpoly().as_poly().real_roots(radicals=False)[-1]
    vec = None
    if r.is_Integer:
        v = list((L-r*sp.eye(n)).nullspace()[0])
        mult = lcm(*(int(a.q) for a in v))
        v = [int(mult*a) for a in v]
        div = gcd(*v)
        vec = tuple(a//div for a in v)
        if vec[0]<0: vec=tuple(-a for a in vec)
        assert min(vec)>0
        assert L*sp.Matrix(vec)==r*sp.Matrix(vec)
    return r,vec

def graph_check(G):
    if not G: return
    G=nx.convert_node_labels_to_integers(G)
    N=[set(G[v]) for v in G]
    g=list(map(len,N)); n=len(G)
    if min(g)<1 or any(len(N[i]&N[j])>1 for i,j in combinations(G,2)): return
    counts['genuine_graphs']+=1
    A=sp.Matrix(n,n,lambda i,j:int(j in N[i]))
    L=nx.Graph(); L.add_nodes_from(G)
    L.add_edges_from((i,j) for i,j in combinations(G,2) if not N[i]&N[j])
    adj=sp.Matrix(n,n,lambda i,j:int(L.has_edge(i,j)))
    assert A*adj-adj*A==sp.Matrix(n,n,lambda i,j:(g[i]-g[j])*(1-A[i,j]))
    counts['commutator_entries']+=n*n
    comps=[]
    for K in nx.connected_components(L):
        K=sorted(K)
        rows=tuple(tuple(int(L.has_edge(i,j)) for j in K) for i in K)
        r,u=radius_and_vector(rows)
        comps.append((K,r,u))
        counts['leave_components']+=1
        if len({L.degree(v) for v in K})>1: counts['nonregular_leave_components']+=1
        if len({g[v] for v in K})==1:
            counts['homogeneous_components']+=1
            if len({L.degree(v) for v in K})>1:
                counts['nonregular_homogeneous_components']+=1
    by_degree=defaultdict(list)
    for K,r,u in comps:
        if len({g[v] for v in K})==1: by_degree[g[K[0]]].append((K,r,u))
    for (K,r,u),(J,s,v) in combinations(comps,2):
        B=A.extract(K,J); total=sum(B)
        Kreg=len({L.degree(i) for i in K})==1
        Jreg=len({L.degree(j) for j in J})==1
        if u is not None and v is not None:
            lhs=(s-r)*(sp.Matrix(u).T*B*sp.Matrix(v))[0]
            rhs=sum(u[a]*v[b]*(g[i]-g[j])*(1-A[i,j]) for a,i in enumerate(K) for b,j in enumerate(J))
            assert lhs==rhs
            counts['integer_perron_weighted_ledgers']+=1
            if lhs!=0: counts['positive_or_negative_weighted_ledgers']+=1
        if max(g[i] for i in K)<min(g[j] for j in J):
            K,J=J,K; r,s=s,r; u,v=v,u; B=B.T; Kreg,Jreg=Jreg,Kreg
        if min(g[i] for i in K)>max(g[j] for j in J):
            counts['separated_original_degree_pairs']+=1
            if total<len(K)*len(J):
                assert bool(r<s)
                counts['strict_inverse_radius_pairs']+=1
                if not (Kreg and Jreg):
                    counts['strict_nonregular_ordering_pairs']+=1
                    examples.setdefault('nonregular_ordering',dict(edges=sorted(map(list,G.edges())),K=K,J=J,r=str(r),s=str(s)))
            else:
                assert r==s
                counts['complete_cross_block_controls']+=1
        if len({g[i] for i in K+J})!=1: continue
        counts['equal_original_degree_pairs']+=1
        if r!=s:
            assert total==0
            counts['distinct_radius_zero_blocks']+=1
            if not(Kreg and Jreg): counts['nonregular_distinct_radius_zero_blocks']+=1
            examples.setdefault('distinct_radius',dict(edges=sorted(map(list,G.edges())),K=K,J=J,r=str(r),s=str(s)))
        elif total:
            assert all(sum(B.row(i))>0 for i in range(len(K)))
            assert all(sum(B.col(j))>0 for j in range(len(J)))
            counts['nonzero_equal_radius_blocks']+=1
            if not(Kreg and Jreg): counts['nonregular_equal_radius_blocks']+=1
            if u is not None and Jreg:
                z=[int(sum(B.row(i))) for i in range(len(K))]
                assert z[0]%u[0]==0
                c=z[0]//u[0]
                assert c>0 and z==[c*a for a in u]
                assert max(u)<=g[K[0]]
                counts['primitive_height_controls']+=1
    for k,fam in by_degree.items():
        groups=defaultdict(set)
        for K,r,u in fam: groups[r].update(K)
        S=set().union(*groups.values()); E=set(G)-S
        m=max(map(len,groups.values())); M=len(S); b=M-m; D=max(g)
        p=0
        for K,J in combinations(groups.values(),2):
            assert not any(N[v]&J for v in K)
            assert len(K)*len(J)==sum(len(N[w]&K)*len(N[w]&J) for w in E)
            p+=len(K)*len(J)
        assert M*b<=2*p<=len(E)*D*(D-1)
        major=max(groups.values(),key=len); minor=S-major
        for i in minor: assert m<=(D-1)*len(N[i]&E)
        assert sum(len(N[i]&E)*(len(N[i]&E)-1) for i in minor)<=len(E)*(len(E)-1)
        counts['spectral_group_ledgers']+=1
        if b: counts['positive_minority_ledgers']+=1

for G in nx.graph_atlas_g(): graph_check(G)
# Additional genuine controls: cycles and sparse joins of triangles, plus Petersen.
for n in range(5,21): graph_check(nx.cycle_graph(n))
for n in range(2,7):
    G=nx.Graph()
    for i in range(n): G.add_edges_from([(2*i,2*i+1),(2*i+1,2*i+2),(2*i+2,2*i)])
    graph_check(G)
graph_check(nx.petersen_graph())
# Deterministic positive controls found by a seeded greedy C4-free search.
for edges in (
    [(0,4),(0,7),(1,5),(1,6),(2,6),(2,7),(3,4),(3,5),(4,5),(4,7),(6,7)],
    [(0,1),(0,2),(0,4),(1,4),(2,3),(2,5),(2,6),(2,7),(3,5),(6,7)],
    [(0,3),(0,7),(1,7),(1,8),(2,4),(2,5),(2,6),(2,7),(3,7),(4,7),(5,6),(7,8)],
):
    graph_check(nx.Graph(edges))

# Explicit scalar threshold with e^2 <= d^3/4. Exact integer arithmetic.
for j in range(101):
    B=2*j+1
    d0=max(256,32*(B+2),4*(j+2)**2)
    for d in (d0,d0+1,d0+2,2*d0,10*d0):
        emax=isqrt(d**3//4)
        for eta in (0,1):
            N=(d+j)**2+(d+j)//2+eta
            D=(N-1)//(d-1)
            assert d*d-B*d<=N<=d*d+B*d and D<=d+B+2
            rmin=N-1-d*(D-1)
            assert rmin>=d//2-1
            for e in sorted({0,1,d,emax//2,emax-1,emax}):
                M=N-e
                assert 32*e<=d*d and 16*M>=15*d*d
                assert 32*D<=33*d
                b1=e*D*(D-1)//M
                assert b1<=2*e
                m=M-b1
                a=(m+D-2)//(D-1)
                assert 6*a>=5*d and 3*a*(a-1)>=2*d*d
                b2=min(b1,e*(e-1)//(a*(a-1)))
                assert 2*b2*d*d<=3*e*e
                assert b2<d//2
                counts['midband_profiles']+=1
                if e>d and b1>=d//2: counts['nontrivial_superlinear_exception_profiles']+=1
                if b2<b1: counts['strict_pair_budget_improvements']+=1
                if e==emax and j in (0,1,10,100) and eta==0 and d==d0:
                    examples[f'midband_j{j}']=dict(d=d,e=e,D=D,N=N,b_first=b1,b_pair=b2,min_component=d//2)
assert counts['nonregular_homogeneous_components']>0
assert counts['nonregular_distinct_radius_zero_blocks']>0
assert counts['strict_nonregular_ordering_pairs']>0
assert counts['strict_inverse_radius_pairs']>0
assert counts['positive_minority_ledgers']>0
print(json.dumps(dict(counts=dict(counts),examples=examples),sort_keys=True,indent=2))
