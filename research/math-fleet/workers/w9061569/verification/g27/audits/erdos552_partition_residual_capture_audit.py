#!/usr/bin/env python3
"""Exact graph partition ledgers and additive spectral capture; no floats.
The full local square-root bound is mathematical. Its rational surrogate
R0=M(1-f(M)), R0^2 <= M^2-C, is tested below.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import json
import networkx as nx
from sympy import Matrix, Rational, eye, ones, trace, zeros


def partitions(L, deg):
    n=len(deg)
    for stride in (2,3,4):
        yield tuple(tuple(range(i,min(i+stride,n))) for i in range(0,n,stride))
    for labels in (deg, [tuple(L[i,j] for j in range(n)) for i in range(n)],
                   [sum(L[i,j] for j in range(n)) for i in range(n)]):
        groups=defaultdict(list)
        for i,v in enumerate(labels): groups[v].append(i)
        yield tuple(tuple(v) for v in groups.values())
    yield (tuple(range(n)),)


def run():
    C=Counter(); examples={}
    gs=[(f'atlas-{i}',g) for i,g in enumerate(nx.graph_atlas_g()) if len(g)>1]
    gs += [(f'C{k}',nx.cycle_graph(k)) for k in range(3,21)]
    gs += [('Petersen',nx.petersen_graph()),('Petersen-line',nx.line_graph(nx.petersen_graph())),('star16',nx.star_graph(16)),('two-triangles',nx.disjoint_union(nx.complete_graph(3),nx.complete_graph(3)))]
    for name,G in gs:
        V=list(G); n=len(V); deg=[G.degree(v) for v in V]; d=min(deg)
        if d==0 or any(len(set(G[v]) & set(G[w]))>1 for v,w in combinations(V,2)):continue
        A=Matrix([[int(G.has_edge(v,w)) for w in V] for v in V]); I=eye(n); L=ones(n)+Matrix.diag(*[g-1 for g in deg])-A*A
        assert all(L[i,i]==0 for i in range(n)) and all(x in (0,1) for x in L)
        C['graphs']+=1; C['irregular']+=len(set(deg))>1
        parts=list(dict.fromkeys(partitions(L,deg)))
        for part in parts:
            assert sorted(x for group in part for x in group)==list(range(n))
            E=zeros(n)
            for group in part:
                for i,j in product(group,repeat=2): E[i,j]=Rational(1,len(group))
            assert E*E==E and trace(E)==len(part)
            rowenergy=sum(sum(sum(L[v,j] for j in group)**2 for v in range(n))/Rational(len(group)) for group in part)
            impurity=sum(sum(sum(L[v,j] for j in group)*(1-sum(L[v,j] for j in group)/Rational(len(group))) for v in range(n)) for group in part)
            assert rowenergy==trace(E*L*L) and impurity==trace(L*L)-rowenergy>=0
            C['partition_ledgers']+=1; C['zero_impurity']+=impurity==0
        if not nx.is_connected(G):continue
        fac=A.charpoly().as_poly().factor_list()[1]
        if any(f.degree()!=1 or not (-f.nth(0)/f.nth(1)).is_Integer for f,m in fac):continue
        roots=sorted(-f.nth(0)/f.nth(1) for f,m in fac); top=roots[-1]
        Ps={}
        for a in roots:
            P=I
            for b in roots:
                if a!=b:P=P*(A-b*I)/(a-b)
            assert P*P==P and A*P==a*P
            Ps[a]=P
        assert trace(Ps[top])==1
        M=(Rational(d-1)*I-A*A)*(I-Ps[top]); rs={a:Rational(d-1)-a*a for a in roots[:-1]}
        up=max([Rational(1)]+list(rs.values())); down=max([Rational(1)]+[-x for x in rs.values()])
        f={a:max(x,0)/up+max(-x,0)/down for a,x in rs.items()}
        assert all(0<=v<=1 for v in f.values())
        B=sum((rs[a]**2*f[a]*Ps[a] for a in rs),zeros(n)); R0=sum((rs[a]*(1-f[a])*Ps[a] for a in rs),zeros(n)); V0=M*M-B
        assert trace(V0)>=0 and all(rs[a]**2*(1-f[a])**2<=rs[a]**2*(1-f[a]) for a in rs)
        C['integral_graphs']+=1; C['integral_irregular']+=len(set(deg))>1
        for part in parts:
            E=zeros(n)
            for group in part:
                for i,j in product(group,repeat=2): E[i,j]=Rational(1,len(group))
            k=len(part); raw=trace(E*M*M); old=trace(B); joint=old+trace(E*V0)
            assert joint==raw+trace((I-E)*B)>=max(raw,old)
            C['spectral_partition_ledgers']+=1
            if joint>max(raw,old):
                C['strict_over_both']+=1
                if k<n and (name in ('Petersen','Petersen-line','C6','star16') or 'first' not in examples):
                    label=name if name in ('Petersen','Petersen-line','C6','star16') else 'first'
                    if label not in examples:
                        examples[label]=dict(graph=name,N=n,d=d,rank=k,cube=str(old),raw=str(raw),joint=str(joint),total=str(trace(M*M)),partition=part)
            for e in (Rational(0),Rational(1,2),Rational(1),Rational(2),Rational(4)):
                Q=sum((Ps[a] for a,x in rs.items() if abs(x)>e),zeros(n)); eps=max(e/up,e/down)
                tail=trace(M*M*Q)
                assert joint<=tail+eps*trace(M*M)+e*e*k
                C['global_cutoff_checks']+=1
                for H in [tuple(i for i in range(n) if deg[i]==max(deg)),tuple(range(n//2))]:
                    P=Matrix.diag(*[int(i in H) for i in range(n)]); local=trace(P*M*M*Q)
                    for rho in (Rational(1,2),Rational(1),Rational(2)):
                        residual=trace(P*R0*E*R0)/(1+rho)-e*e*k/rho
                        assert local>=trace(P*B)-eps*trace(P*M*M)+residual
                        C['local_rational_surrogate_checks']+=1
    for a,f,p,eps,H in product([F(i,2) for i in range(9)], [F(i,4) for i in range(5)], [F(i,4) for i in range(5)], [F(0),F(1,2),F(1)], [F(0),F(1),F(4)]):
        for q in (0,1):
            if q==0 and (f>eps or a>H):continue
            joint=a*f+a*(1-f)*p
            assert joint==a*p+a*f*(1-p)>=max(a*f,a*p)
            assert joint<=a*q+eps*a+H*p
            C['rational_pointwise_checks']+=1
    # Scalar separation only: not asserted to satisfy other graph constraints.
    tau=F(1,5); cube=F(3,20); raw=F(1,5); captured_cube=F(1,20); joint=cube+raw-captured_cube
    assert cube+6*tau*tau<=F(1,2) and raw+6*tau*tau<=F(1,2) and joint+6*tau*tau>F(1,2)
    return dict(counts=dict(sorted(C.items())),examples=examples,scalar_separation=dict(tau=str(tau),cube=str(cube),raw=str(raw),captured_cube=str(captured_cube),joint=str(joint),not_graph=True),passed=True)

if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
