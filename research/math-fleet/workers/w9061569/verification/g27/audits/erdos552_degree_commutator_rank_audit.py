#!/usr/bin/env python3
"""Exact rank, weighted fourth-moment and partition row ledgers."""
from collections import Counter
from itertools import combinations, product
import json
import networkx as nx
from sympy import Matrix, eye, ones, Rational, trace, zeros
from erdos552_partition_residual_capture_audit import partitions


def rank(A):
    return A.to_DM().rank()


def run():
    C=Counter(); examples={}
    gs=[(f'atlas-{i}',g) for i,g in enumerate(nx.graph_atlas_g()) if len(g)>1]
    gs += [(f'C{k}',nx.cycle_graph(k)) for k in range(3,21)]
    gs += [('Petersen',nx.petersen_graph()),('Petersen-line',nx.line_graph(nx.petersen_graph())),('star16',nx.star_graph(16)),('two-triangles',nx.disjoint_union(nx.complete_graph(3),nx.complete_graph(3)))]
    for name,G in gs:
        V=list(G); n=len(V); deg=[G.degree(v) for v in V]; d=min(deg)
        if d==0 or any(len(set(G[v]) & set(G[w]))>1 for v,w in combinations(V,2)):continue
        A=Matrix([[int(G.has_edge(v,w)) for w in V] for v in V]); I=eye(n); J=ones(n); D=Matrix.diag(*[g-1 for g in deg]); L=J+D-A*A
        B=A*D-D*A; assert B.T==-B and B==A*(L-J)-(L-J)*A
        s=[sum(B[i,j]**2 for j in range(n)) for i in range(n)]; F2=sum(s); F4=2*sum(x*x for x in s)-sum(x**4 for x in B)
        assert trace(B*B.T)==F2 and trace((B*B.T)**2)==F4
        rB=rank(B); assert rB%2==0 and rB*F4>=F2**2
        mean=Rational(sum(deg),n); var=sum((g-mean)**2 for g in deg)/n
        B1=Rational(d,n)*(J*D-D*J); B0=B-B1
        assert rank(B1)<=2 and trace(B1*B1.T)==2*d*d*var
        assert trace(B1**4)==2*d**4*var**2
        cross=4*trace(B0**3*B1)+4*trace(B0**2*B1**2)+2*trace(B0*B1*B0*B1)+4*trace(B0*B1**3)
        assert F4==trace(B0**4)+trace(B1**4)+cross
        assert rank(B0)<=rB+2
        f20=trace(B0*B0.T); f40=trace(B0**4)
        assert rank(B0)*f40>=f20*f20
        C['centered_fourth_expansions']+=1
        rL=rank(L); assert rB<=2*(rL+1)
        C['graphs']+=1; C['irregular']+=len(set(deg))>1; C['nonzero_commutator']+=rB>0; C['positive_rank_lower_bound']+=rB>2
        C['sharp_rank_budget']+=rB==2*(rL+1)
        if len(set(deg))==2:
            a,b=sorted(set(deg)); lo=[i for i in range(n) if deg[i]==a]; hi=[i for i in range(n) if deg[i]==b]; X=A.extract(hi,lo)
            rr=rank(X); assert rB==2*rr
            assert trace((X*X.T)**2)==sum(sum(X[i,j] for j in range(X.cols))**2 for i in range(X.rows))+sum(sum(X[i,j] for i in range(X.rows))**2 for j in range(X.cols))-sum(X)
            C['two_class_cross_rank_checks']+=1
            if n in (d*d+d//2,d*d+d//2+1):
                C['nearest_band_two_class']+=1
                if rB>2 and 'nearest_band' not in examples:
                    examples['nearest_band']=dict(graph=name,N=n,d=d,degrees=deg,cross_rank=rr,rankL=rL,rank_lower_bound=rr-1,weighted_trace2=int(F2),weighted_trace4=int(F4))
        for gamma,lam in product([Rational(-1),Rational(0),Rational(1,2),Rational(2)],[-1,0,1,2]):
            M=L-gamma*D-lam*I; rr=rank(M)
            assert A*(M-J)-(M-J)*A==(1-gamma)*B
            assert rB<=2*(rr+1)
            C['affine_shift_rank_checks']+=1
            if rB>2 and rr==rB//2-1 and 'sharp_shift' not in examples:
                examples['sharp_shift']=dict(graph=name,N=n,d=d,degrees=deg,gamma=str(gamma),lam=lam,rank_shift=rr,commutator_rank=rB)
        for part in dict.fromkeys(partitions(L,deg)):
            E=zeros(n)
            for group in part:
                for i,j in product(group,repeat=2): E[i,j]=Rational(1,len(group))
            k=len(part); R=L*(I-E); rr=rank(R); mixed=sum(any(R[i,j]!=0 for j in range(n)) for i in range(n)); impurity=trace(R*R.T)
            assert rr>=rL-k and rr<=mixed and impurity>=Rational(mixed,2)
            assert mixed>=rB//2-1-k
            C['partition_row_checks']+=1; C['positive_commutator_partition_bound']+=rB//2-1-k>0
            if rB//2-1-k>0 and 'partition' not in examples:
                examples['partition']=dict(graph=name,N=n,d=d,rank_commutator=rB,rankL=rL,cells=k,mixed_rows=mixed,impurity=str(impurity),lower=rB//2-1-k)
    # Exact Bernoulli reduction and moment ratios for bounded discrete degree laws.
    for i in range(1,100):
        p=Rational(i,100); q=p*(1-p); mu4=p*(1-p)**4+(1-p)*p**4
        assert mu4+3*q*q==q and q*q/(mu4+3*q*q)==q
        assert mu4+2*q*q==q*(1-q) and q*q/(mu4+2*q*q)==q/(1-q)
        C['bernoulli_moment_checks']+=1
    for s,l in [(s,l) for s in range(2,102) for l in range(1,s)]:
        assert l*(1-Rational(l,s))>=Rational(1,2)
        C['impure_row_scalar_checks']+=1
    return dict(counts=dict(sorted(C.items())),examples=examples,passed=True)

if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
