"""Exact graph and rational controls for the two-square rank argument.
Requires networkx, numpy, sympy. No floating-point spectral tests.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import gcd
import json
import networkx as nx
import numpy as np
import sympy as sp


def rank(M):
    return sp.polys.matrices.DomainMatrix.from_Matrix(sp.Matrix(M.tolist())).rank()


def sqnorm(M):
    return sum(int(x)**2 for x in M.flat)


def distZ(x):
    f = x - x.numerator//x.denominator
    return min(f, 1-f)


def audit():
    codes = ['Iu?gqWcCg', 'I{c?YGTH_', 'It?iWpACW', 'I{PG`CUAo', 'ItPHOSPDG',
             'J?QIc_qYTH?', 'QIQ?_LLh@?_Ha?s?@OO_[_@Oa?g',
             'RPg?_@@A[CH?BcCPGPCAQTG?CD@G@G']
    graphs = [g for g in nx.graph_atlas_g() if len(g)>=2 and
              all(len(set(g[u])&set(g[v]))<=1 for u,v in combinations(g,2))]
    graphs += [nx.from_graph6_bytes(c.encode()) for c in codes]
    graphs += [nx.from_sparse6_bytes(c.encode()) for c in
        [':R__@_bbC`CaD`EdFG_BgHIeFIaCJcE_HMaFMbGOkLNP',
         ':R__@_bbC`CaD`EdFG_BeFIiJaCKgHKL`DKbGaFOkNOP']]
    graphs += [nx.petersen_graph(),nx.cycle_graph(6),nx.cycle_graph(7),
               nx.disjoint_union(nx.complete_graph(3),nx.complete_graph(3)),
               nx.complete_bipartite_graph(1,9)]
    C=Counter(); controls=[]
    for G in graphs:
        A=np.array([[int(x) for x in row] for row in nx.to_numpy_array(G)],dtype=object)
        N=len(A); I=np.eye(N,dtype=object); J=np.ones((N,N),dtype=object)
        A2=A@A; deg=A.sum(1); d0=min(map(int,deg))
        assert all(A2[i,j]<=1 for i,j in combinations(range(N),2))
        assert all(A2[i,i]==deg[i] for i in range(N))
        C['graphs']+=1; C['irregular_graphs']+=int(min(deg)!=max(deg))
        char=sp.Matrix(A.tolist()).charpoly().as_poly()
        factors=sp.factor_list(char)[1]
        integer_roots={int(-f.nth(0)):k for f,k in factors if f.degree()==1}
        for d in sorted({d0,max(0,d0-1)}):
            u=deg-d; H=A@u; t=N-d*d; Q=J+d*I-A2; q=Q.sum(1)
            Q2=Q@Q; qcap=max(sum(abs(int(x)) for x in row) for row in Q)
            su=sum(u); x=N*u-su
            assert all(q[i]==t+d-d*u[i]-H[i] for i in range(N))
            assert all(Q2[i,i]==q[i]+u[i]*(u[i]-1) for i in range(N))
            assert sqnorm(Q)==N*(t+d)-(2*d+1)*su
            assert sqnorm(A@x)<=(d+qcap)*sqnorm(x)
            C['degree_ledgers']+=1; C['diagonal_entries']+=N
            C['negative_diagonal_ledgers']+=int(any(Q[i,i]<0 for i in range(N)))
            C['centered_nonzero_ledgers']+=int(sqnorm(x)>0)
            C['nearest_band_ledgers']+=int(N in (d*d+d//2,d*d+d//2+1))
            vals=sorted(set(range(4))|{abs(z) for z in integer_roots})
            for m,n in combinations_with_replacement(vals,2):
                a=m*m; b=n*n; c=a+b-2*d; p=(d-a)*(d-b)
                Fmat=(A2-a*I)@(A2-b*I); R=Q2+c*Q+p*I
                assert np.array_equal(Fmat-R,J@(J-Q+(d-b)*I)+((d-a)*I-Q)@J)
                assert all(R[i,i]==q[i]+u[i]*(u[i]-1)+c*(1-u[i])+p for i in range(N))
                rf=rank(Fmat); rr=rank(R)
                annihilated=sum(k for z,k in integer_roots.items() if abs(z) in (m,n))
                assert rf==N-annihilated and rr<=rf+2
                assert sum(abs(R[i,i]) for i in range(N))**2<=rr*sqnorm(R)
                assert sqnorm(Q2+c*Q)<=(qcap+abs(c))**2*sqnorm(Q)
                C['rank_ledgers']+=1; C['rank_two_correction_tight']+=int(rr==rf+2)
                C['nonzero_integer_sector']+=int(annihilated>0)
                if d==d0 and N in (d*d+d//2,d*d+d//2+1) and rf<=1:
                    controls.append(dict(graph6=nx.to_graph6_bytes(G,header=False).decode().strip(),
                        N=N,d=d,m=m,n=n,rankF=rf,rankR=rr,integer_roots=integer_roots))
    # Exact integer degree-distribution costs; this checks the mean constraint.
    for k in range(1,8):
        for vals in combinations_with_replacement(range(-2,5),k):
            alpha=F(sum(vals),k)
            for ell in range(-5,9):
                K=F(2*ell+1,2)
                L=sum(abs(K-alpha-v) for v in vals)/k
                assert L>=F(3,8)
                assert distZ(K)<=3*L
                C['half_integer_distribution_checks']+=1
                C['sharp_half_integer_cost']+=int(L==F(3,8))
    # Exact rational square-gap positions and all fixed offsets in this grid.
    for q0 in range(1,13):
        for p0 in range(1,2*q0):
            if gcd(p0,q0)!=1: continue
            theta=F(p0,q0)
            for k,l in product(range(-4,5),repeat=2):
                P=(theta-2*k)*(theta-2*l)
                assert P.denominator==q0*q0
                for j in range(4):
                    K=F(4*j+3,2)+P
                    assert distZ(K)>=F(1,2*q0*q0)
                    C['rational_gap_checks']+=1
    for den in range(1,81):
        for num in range(den//2+1):
            x=F(num,den); B=2*x*x-x+F(1,2)
            cap=F(9,4)*(F(3,2)-2*x)
            assert B*B-F(14,243)*cap==(6*x-1)**2*(6*x*x-4*x+3)/54
            assert B*B>=F(14,243)*cap
            C['optimized_constant_checks']+=1
            C['sharp_optimized_cost']+=int(B*B==F(14,243)*cap)
            for P in range(-15,16,2):
                L=(1-x)*abs(P+F(3,2)-x)+x*abs(P+F(1,2)-x)
                assert L>=B
                C['odd_product_cost_checks']+=1
    assert controls and C['negative_diagonal_ledgers'] and C['sharp_optimized_cost']
    return dict(counts=dict(C), small_nearest_band_controls=controls,passed=True)

if __name__=='__main__':
    print(json.dumps(audit(),indent=2,sort_keys=True))
