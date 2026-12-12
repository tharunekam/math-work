"""Exact audit of cubic annihilator rank/half-integer obstruction.
No claimed large-band realization; finite arithmetic checks are symbolic parameter bounds.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json
import networkx as nx
import sympy as sp

x=sp.Symbol('x')

def c4free(G):
    ns=[set(G[v]) for v in G]
    return all(len(a&b)<=1 for a,b in combinations(ns,2))

def graph_list():
    for G in nx.graph_atlas_g():
        if len(G)>1 and nx.is_connected(G) and c4free(G):
            yield G
    for n in range(5,21): yield nx.cycle_graph(n)
    yield nx.petersen_graph()
    yield nx.hoffman_singleton_graph()
    for q in (2,3,5):
        pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
        G=nx.Graph(); G.add_nodes_from(range(2*len(pts)))
        for i,u in enumerate(pts):
            for j,v in enumerate(pts):
                if sum(a*b for a,b in zip(u,v))%q==0: G.add_edge(i,len(pts)+j)
        yield G

counts=dict(graph_controls=0,regular_controls=0,irregular_controls=0,edge_walk_checks=0,polynomial_checks=0,exact_annihilators=0,nonzero_rank_checks=0,nearest_band_controls=0,finite_parameter_checks=0)
annihilators=[]
for G in graph_list():
    assert c4free(G)
    N=len(G); deg=list(dict(G.degree()).values())
    A=sp.Matrix(nx.to_numpy_array(G,dtype=int).tolist()); A2=A*A; A3=A2*A
    counts['graph_controls']+=1
    for u,v in combinations(range(N),2):
        if A[u,v]:
            assert A3[u,v]==deg[u]+deg[v]-1
            counts['edge_walk_checks']+=1
    if len(set(deg))!=1:
        counts['irregular_controls']+=1; continue
    d=deg[0]; counts['regular_controls']+=1
    if d<1: continue
    K=N-d*d; H=N-d-1; B2=K+2*d-2
    assert B2>=0
    tau=sp.trace(A3); t=F(int(tau),N)
    assert 0<=t<=d
    assert sp.trace(A2*A2)==N*d*(2*d-1)
    char=sp.Poly(A.charpoly(x).as_expr(),x)
    non=char.exquo(sp.Poly(x-d,x)); fac=sp.factor_list(non)[1]
    # All products of distinct nonprincipal irreducible factors of degree at most 3,
    # padded with zero roots; includes arbitrary cubic with no nonzero roots.
    polys=set()
    for sz in range(min(3,len(fac))+1):
        for inds in combinations(range(len(fac)),sz):
            f=sp.Poly(1,x)
            for i in inds: f*=fac[i][0]
            if f.degree()>3: continue
            f*=sp.Poly(x**(3-f.degree()),x)
            polys.add(tuple(map(int,f.all_coeffs())))
    for _,a,b,c in sorted(polys):
        f=sp.Poly(x**3+a*x*x+b*x+c,x)
        r=N-1-sum(p.degree()*e for p,e in fac if f.rem(p).is_zero)
        gamma=F(d**3+a*d*d+b*d+c,N)
        R=A3+a*A2+b*A+c*sp.eye(N)-sp.Rational(gamma.numerator,gamma.denominator)*sp.ones(N)
        delta0=F(int(tau),N)+a*d+c-gamma
        delta1=2*d-1+b+F(a)*t/d-gamma
        assert F(sp.trace(R))==N*delta0
        assert F(sp.trace(A*R))==N*d*delta1
        z=d-1+a
        assert H*(z-gamma)==(K-1)*z+(a+1)*t-d*delta1-delta0
        frob=F(sum(y*y for y in R))
        # |f(lambda)| <= 8 B^3 for all nonprincipal eigenvalues.
        assert frob<=r*64*B2**3
        dist=abs(gamma-round(gamma))
        assert frob>=N*N*dist*dist
        assert (frob==0)==(r==0)
        if r==0:
            assert gamma.denominator==1
            assert H*(z-gamma)==(K-1)*z+(a+1)*t
            counts['exact_annihilators']+=1
            if [N,d] not in annihilators: annihilators.append([N,d])
        else: counts['nonzero_rank_checks']+=1
        if N in (d*d+d//2,d*d+d//2+1): counts['nearest_band_controls']+=1
        counts['polynomial_checks']+=1

for j in range(101):
    h=j+1
    for dd in (0,1,2,17,1000,1000000):
        d=10000*h**4+dd
        for eta in (0,1):
            N=(d+j)**2+(d+j)//2+eta; K=N-d*d; H=N-d-1
            B2=K+2*d-2
            # Ceiling square root for exact arithmetic upper bound.
            B=isqrt(B2); B+=B*B<B2
            M=8*B**3
            err=abs(2*K-2-(4*j+1)*d)*(d-1)+6*(K-1)*B+2*(3*B+1)*d+(4*j+1)*(K-1)+F(2*d*M*(B+1),N)
            assert 2*err<H
            assert F(N*N,16*64*B2**3)>=F(d,65536*h**6)
            counts['finite_parameter_checks']+=1

counts['exact_annihilator_order_degree_pairs']=sorted(annihilators)
print(json.dumps(counts,sort_keys=True,indent=2))
