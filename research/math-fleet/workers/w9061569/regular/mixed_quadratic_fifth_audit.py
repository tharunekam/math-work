"""Exact finite checks of the mixed quadratic fifth-moment ledgers.
Actual C4-free graphs are separate from synthetic parameter controls.
No large Ramsey witness or universal nonexistence is asserted.
"""
from collections import Counter
from itertools import combinations,product
from math import gcd
import json
import networkx as nx
import numpy as np
import sympy as sp
C=Counter(); examples=[]; X=sp.Symbol('x')

def graphs():
    for i,G in enumerate(nx.graph_atlas_g()):
        if len(G)>1 and nx.is_connected(G):yield f'atlas-{i}',G
    for n in (8,9,10,12,15,20):yield f'C{n}',nx.cycle_graph(n)
    for f in (nx.petersen_graph,nx.heawood_graph,nx.dodecahedral_graph,nx.hoffman_singleton_graph,nx.desargues_graph,nx.pappus_graph):yield f.__name__,f()
    for q in (2,3,5):
        pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
        G=nx.Graph();G.add_nodes_from(range(len(pts)))
        for i,a in enumerate(pts):
            for j,b in enumerate(pts):
                if i<j and sum(x*y for x,y in zip(a,b))%q==0:G.add_edge(i,j)
        yield f'polarity-{q}',G

def tr(M):return int(np.trace(M))
for name,G in graphs():
    ns=[set(G[v]) for v in G]
    if any(len(a&b)>1 for a,b in combinations(ns,2)):continue
    C['graphs']+=1
    A=nx.to_numpy_array(G,dtype=np.int64);n=len(A);g=A.sum(1);d=int(min(g));u=g-d;s=n-d*d
    C['irregular_graphs']+=int(max(g)>d)
    I=np.eye(n,dtype=np.int64);J=np.ones((n,n),dtype=np.int64);one=np.ones(n,dtype=np.int64)
    A2=A@A;A3=A2@A;A4=A2@A2;A5=A4@A
    L=J+np.diag(g-1)-A2;R=L-np.diag(u)
    assert np.all(np.diag(L)==0) and np.all((L==0)|(L==1))
    assert np.array_equal(R@one,(s+d-1)*one-d*u-A@u)
    assert tr(A4)==int((2*g*g-g).sum()) and tr(A2@L)==0 and tr(A3)<=sum(g)
    assert tr(A@R@R)==tr(A@L@L)-int(np.sum(A*L*(u[:,None]+u[None,:])))
    assert tr(A@R@R)>=-2*int(max(u))*int(sum(g))
    baseline=n*int(sum(g))-2*int(g@R@one)
    assert baseline==(n-2*(s+d-1))*int(sum(g))+4*d*int(g@u)+2*int(u@A@u)
    assert tr(A2@(J-R))==int(g@g+g@u)
    C['graph_ledgers']+=1
    for t,V,B,D in ((1,1,0,0),(2,3,-1,2),(3,1,4,-3),(-2,4,1,3),(1,2,-2,0)):
        v=-V;a=t+v;b0=t*v-B-D-2;c0=t*D+v*B+a
        const=(d+B)*(d+D)-(d-1)**2
        F=(A2-t*A-(d+B)*I)@(A2-v*A-(d+D)*I)
        assert np.array_equal(F,(J-R)@(J-R)-a*A@(J-R)+b0*A2+c0*A+const*I)
        assert tr(A@F)==baseline+tr(A@R@R)-a*tr(A2@(J-R))+b0*tr(A3)+c0*tr(A2)
        assert tr(A@F)==tr(A5)-a*tr(A4)+(t*v-2*d-B-D)*tr(A3)+(t*(d+D)+v*(d+B))*tr(A2)
        C['fifth_expansions']+=1
    poly=sp.Poly(sp.Matrix(A.tolist()).charpoly(X).as_expr(),X)
    factors=sp.factor_list(poly)[1]
    quadratics=[(f,m) for f,m in factors if f.degree()==2 and f.TC()<0]
    for (f,m),(h,k) in combinations(quadratics,2):
        C['actual_mixed_pair_controls']+=1
        t,b=-int(f.all_coeffs()[1]),-int(f.TC());v,c=-int(h.all_coeffs()[1]),-int(h.TC())
        assert sp.rem((X*X-d)**2,f.as_expr(),X)==sp.rem((t*X+b-d)**2,f.as_expr(),X)
        B=b-d;D=c-d
        E=(t*t+2*b)**2-2*b*b-2*d*(t*t+2*b)+2*d*d
        assert E==2*t*t*d+t**4+4*t*t*B+2*B*B
        if len(examples)<8:examples.append(dict(name=name,n=n,d=d,first=str(f.as_expr()),second=str(h.as_expr()),m=m,k=k))
for t,V in product(range(1,15),repeat=2):
    for j in range(10):
        rhs=(t+V)*(4*j-1-4*t*V)
        solvable=rhs%(4*gcd(t,V))==0
        assert solvable==(((t+V)//gcd(t,V))%4==0)
        if solvable:
            assert t*V>=3
            if 2*t*V<=4*j+3:
                assert j>=1
                if j==1:assert (t,V) in ((1,3),(3,1))
                C['admissible_limit_profiles']+=1
        C['integer_congruence_checks']+=1
for t,V,B,D in product(range(1,5),range(1,5),range(-8,9),range(-8,9)):
    K=max(abs(V*B+t*D),B-D,t*D-V*B,0)
    assert -K<=V*B and (t+V)*B<=(t+1)*K
    C['one_sided_offset_bounds']+=1
print(json.dumps(dict(passed=True,counts=dict(C),actual_quadratic_controls=examples),indent=2,sort_keys=True))
