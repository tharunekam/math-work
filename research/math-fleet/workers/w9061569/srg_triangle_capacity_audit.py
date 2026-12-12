#!/usr/bin/env python3
"""Exact graph and scalar regression for SRG template / triangle incidence capacity."""
import json
from collections import Counter
from fractions import Fraction
import networkx as nx
import numpy as np


def matrices(G):
    A = nx.to_numpy_array(G, dtype=np.int64)
    P = A @ A
    n = len(A)
    if np.any((P - np.diag(np.diag(P))) > 1):
        return None
    L = np.ones((n,n),dtype=np.int64)-np.eye(n,dtype=np.int64)-(P-np.diag(np.diag(P)))
    assert np.all((L==0)|(L==1))
    return A,L


def projective_incidence(q):
    # Prime q; normalized projective triples.
    pts=[(1,a,b) for a in range(q) for b in range(q)] + [(0,1,a) for a in range(q)] + [(0,0,1)]
    G=nx.Graph()
    G.add_nodes_from(range(2*len(pts)))
    for i,p in enumerate(pts):
        for j,l in enumerate(pts):
            if sum(a*b for a,b in zip(p,l))%q==0:
                G.add_edge(i,j+len(pts))
    return G


def graphs():
    for g in nx.graph_atlas_g():
        if len(g)>=2 and min(dict(g.degree()).values())>=1:
            yield g
    for n in range(3,31):
        yield nx.cycle_graph(n)
    yield nx.petersen_graph()
    yield nx.hoffman_singleton_graph()
    for q in (2,3,5,7):
        yield projective_incidence(q)


def test_graph(G, counts, controls):
    data=matrices(G)
    if data is None: return
    A,L=data
    n=len(A); g=A.sum(axis=1); ell=L.sum(axis=1); k=int(max(ell)); D=int(max(g))
    d=int(min(g)); X=A*L; b=X.sum(axis=1); B=int(b.sum()); T=int((b*(b-1)).sum())
    Q=L@L; I=np.eye(n,dtype=bool); E_l=L.astype(bool); E_n=~E_l & ~I
    H=int((X*Q).sum()); slots=int(ell.sum())-B
    total_pairs=0; exact_sq=0; marks=np.zeros((n,n),dtype=np.int64)
    local=[]
    for v in range(n):
        S=np.flatnonzero(X[v]); R=np.flatnonzero(E_l[v] & ~A[v].astype(bool))
        a=L[np.ix_(R,S)].sum(axis=1)
        hv=int(a.sum()); pv=int((a*(a-1)).sum()); qv=int((a*a).sum())
        assert hv==int(Q[v,S].sum())
        assert hv*hv<=len(R)*qv
        assert qv==hv+pv
        sub=Q[np.ix_(S,S)]-np.eye(len(S),dtype=np.int64)*ell[S]
        rhs=int(sub.sum())-len(S)*(len(S)-1)
        assert pv<=rhs
        for y in S:
            for z in S:
                if y!=z: marks[y,z]+=1
        local.append((v,S,R,hv,pv)); total_pairs+=pv; exact_sq+=qv
    assert int(marks.max())<=1
    assert np.all(marks[~E_n]==0)
    assert int(marks.sum())==T
    assert H==sum(row[3] for row in local)
    assert H*H<=slots*exact_sq
    assert exact_sq==H+total_pairs
    assert H<=k*B and T<=(D-1)*B
    counts['graphs']+=1; counts['irregular']+=int(d!=D); counts['regular']+=int(d==D)
    counts['triangle_free']+=int(B==int(g.sum())); counts['mixed_triangle_edges']+=int(0<B<int(g.sum()))
    counts['positive_H']+=int(H>0); counts['positive_pair_budget']+=int(total_pairs>0)
    for lam in sorted(set(range(min(k+2,8)))|{max(0,k-1),k}):
        for mu in sorted(set(range(5))|{int(Q[E_n].max()) if E_n.any() else 0}):
            template=lam*L+mu*E_n.astype(np.int64)
            signed=Q-template; signed[I]=0
            E=int(np.abs(signed).sum()); neg=int(np.maximum(-signed,0).sum())
            EB=int(np.abs(signed[X.astype(bool)]).sum())
            F=int((marks*np.abs(signed)).sum())
            M=max(mu-1,0)
            assert EB+F<=E
            assert total_pairs<=M*T+F
            assert H*H<=slots*(H+M*T+F)
            assert H*H<=n*k*((k+M*(D-1))*B+E)
            Delta=int((ell*(ell-1)).sum())-mu*(n*(n-1)-int(ell.sum()))
            delta=Delta-lam*int(ell.sum())
            assert delta==int(signed.sum())
            assert E==delta+2*neg
            assert neg>=lam*B-H
            assert E>=delta+2*lam*B-2*H
            assert E>=-delta
            if d==D:
                assert np.all(ell==k)
                assert delta==n*(k*(k-1-lam)-mu*(n-1-k))
            if 2*B<=int(ell.sum()):
                assert (int(ell.sum())-B)*E>=B*Delta-int(ell.sum())*H
            else:
                assert E>=Delta-2*H
            counts['templates']+=1
            counts['strict_signed_over_unsigned']+=int(delta+2*lam*B-2*H>abs(delta))
            counts['strict_capacity']+=int(H*H<n*k*((k+M*(D-1))*B+E))
            if E==0:
                counts['exact_templates']+=1
                if lam>0 and B>0:
                    counts['exact_positive_lambda_B']+=1
                    for v,S,R,hv,pv in local:
                        bv=len(S)
                        if bv:
                            assert lam*lam*bv<=(int(ell[v])-bv)*(lam+M*(bv-1))
                    if len(controls)<12: controls.append({'n':n,'d':d,'D':D,'k':k,'lambda':lam,'mu':mu,'B':B})


def scalar_checks():
    cnt=0
    # Check the optimal two-line envelope at every relevant slope breakpoint,
    # where all values and coefficients are exact rationals.
    for j in range(11):
        beta=Fraction(4*j+3,2)
        for i in range(1,101):
            rho=Fraction(i,100)
            frac=beta*beta-int(beta*beta)
            target=min(1-frac,frac if beta<=2*rho else frac*rho/(beta-rho))
            for mu in range(int(beta*beta)+3):
                delta=beta*beta-mu
                slopes={Fraction(0), max(Fraction(0),delta/beta),max(Fraction(0),delta/(beta-rho)),Fraction(2)*beta+2}
                for a in slopes:
                    e=max(abs(delta-beta*a),delta-(beta-2*rho)*a)
                    assert e>=target
                    cnt+=1
    odd_survivors=[]
    for b in range(1,64,2):
        if 64*b<=(93-b)*(b+7): odd_survivors.append(b)
    assert max(odd_survivors)==37
    return cnt,odd_survivors


def main():
    counts=Counter(); controls=[]
    for G in graphs(): test_graph(G,counts,controls)
    cnt,odd=scalar_checks()
    assert counts['graphs']>0 and counts['irregular']>0 and counts['triangle_free']>0
    assert counts['strict_signed_over_unsigned']>0 and counts['positive_H']>0
    out={'all_passed':True,'counts':dict(sorted(counts.items())),'exact_scalar_breakpoint_checks':cnt,'order4000_local_odd_survivors':odd,'exact_positive_lambda_B_controls':controls}
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__=='__main__': main()
