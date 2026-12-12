#!/usr/bin/env python3
"""Exact checks for residual commutator/degree dispersion and zero-template wedge cost.
The graph extraction and asymptotic theorem are proved separately. No large
near-square graph or canonical Ramsey solution is claimed by this audit.
"""
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import numpy as np
import networkx as nx


def polarity(p):
    pts = [(1,x,y) for x in range(p) for y in range(p)] + [(0,1,x) for x in range(p)] + [(0,0,1)]
    G=nx.empty_graph(len(pts))
    for i,j in combinations(range(len(pts)),2):
        x,y=pts[i],pts[j]
        if (x[0]*y[2]+x[2]*y[0]-2*x[1]*y[1])%p==0:
            G.add_edge(i,j)
    return G


def audit():
    counts=Counter()
    graphs=[G for G in nx.graph_atlas_g() if len(G)>=2 and min(dict(G.degree()).values())>=1]
    graphs += [nx.cycle_graph(n) for n in range(3,19)]
    graphs += [nx.petersen_graph(), nx.hoffman_singleton_graph()]
    graphs += [polarity(p) for p in (3,5,7,11,17)]
    for G in graphs:
        A=nx.to_numpy_array(G,dtype=np.int64); N=len(A)
        g=A.sum(axis=1); d=int(g.min()); D=int(g.max())
        I=np.eye(N,dtype=np.int64); J=np.ones_like(A)
        A2=A@A
        if np.any((A2-np.diag(g))>1): continue
        L=J-I+np.diag(g)-A2; ell=L.sum(axis=1); k=int(ell.max())
        assert np.all((L==0)|(L==1)) and np.array_equal(L,L.T)
        counts['genuine_graphs']+=1
        counts['irregular_graphs']+=int(D>d)
        L2=L@L
        P=int(np.abs(ell[:,None]-ell[None,:]).sum())
        edgeP=int((L*np.abs(ell[:,None]-ell[None,:])).sum())
        assert N*edgeP<=2*k*P
        x=N*g-int(g.sum()); y=N*ell-int(ell.sum())
        ax=A@x; pax=N*ax-int(ax.sum())
        assert np.array_equal(N*y+(int(g.sum())-N)*x,-pax)
        V=int(x@x); W=int(y@y); K=D-1+k
        assert int(ax@ax)<=K*V
        assert int(pax@pax)<=N*N*K*V
        assert N*W<=N*N*k*P  # weak bound; stronger below from pair identity
        assert N*W==int(((ell[:,None]-ell[None,:])**2).sum())*N*N//2
        assert W<=N*k*P//2
        q,major=Counter(map(int,g)).most_common(1)[0]; h=N-major
        assert h*N*N<=2*V
        kq=N-1-q*(q-1); T=int(np.abs(ell-kq).sum())
        assert T<=(q-1+D)*int(np.abs(g-q).sum())
        assert T<=(q-1+D)*(D-d)*h
        if D>d and T: counts['positive_modal_transport']+=1
        exact_norm_regime=d>=2 and (d-2)**2>=4*K
        if exact_norm_regime:
            assert d*d*V<=4*W
            counts['strong_variance_regime']+=1
        wedge=int((ell*(ell-1)).sum()-(L*L2).sum())
        assert wedge==int(((J-I-L)*L2).sum()) and wedge>=0
        counts['positive_open_wedges']+=int(wedge>0)
        assert np.all(ell[g%2==1]>=1)
        # At each graph check a finite grid of integer templates, plus the exact
        # lambda/mu values when L happens to be strongly regular.
        vals=sorted(set([0,1,min(2,k),max(0,k-1),k]))
        for lam,mu in product(vals,repeat=2):
            R=L2-lam*L-mu*(J-I-L)-np.diag(ell)
            E=int(np.abs(R).sum()); counts['templates']+=1
            assert not np.any(np.diag(R))
            # Commutator is verified by actual matrix multiplication for all
            # small graphs and a selected positive-mu/zero-mu template on large ones.
            C=(ell[:,None]-ell[None,:])*(L-mu)
            if N<=50 or (lam==0 and mu in (0,1)):
                assert np.array_equal(L@R-R@L,C)
                counts['matrix_commutators']+=1
            assert int(np.abs(C).sum())<=2*k*E
            if mu>=1:
                assert N*P<=2*N*k*E+2*k*P
                if 4*k<=N:
                    assert P<=4*k*E
                    counts['nonedge_dispersion']+=1
                    counts['positive_nonedge_dispersion']+=int(P>0)
                    if exact_norm_regime:
                        # V and W are N^2 times centered squared norms.
                        assert N*V*d*d<=16*k*k*E*N*N
                        counts['variance_transfer']+=1
            else:
                cost=int((ell*np.abs(ell-1-lam)).sum())
                assert cost<=E
                counts['zero_template_cost']+=1
                counts['tight_zero_template_cost']+=int(cost==E)
                counts['positive_tight_zero_template_cost']+=int(cost==E and E>0)
            if E==0 and mu>=1: counts['exact_positive_mu_controls']+=1
            if E==0 and mu==0 and k>0: counts['exact_nonempty_zero_mu_controls']+=1
    # Independent exact arithmetic for every j tested and positive mu at the
    # extremal lambda (nearest integer; all others have no smaller residual).
    for j in range(12):
        a=4*j+3
        for step in (0,1,5,30,100,10000):
            m=8*a**5+j+step
            m+=(2-m)%6
            d=m-j; N=m*m+m//2+1; k=N-1-d*(d-1)
            assert d>=8*a**5 and d*d<=N and 4*k<=N and k<=a*d
            assert (d-2)**2>=4*(d+2*a-1+k)
            for q in range(d,m+2):
                kq=N-1-q*(q-1)
                if q>m:
                    assert kq<=-Fraction(d,2)
                    assert N*N*4*a*(1+768*a**4)>=512*a**3*N*d
                    counts['high_modal_degree_cases']+=1
                    continue
                ap=4*(m-q)+3
                assert q>=8*ap**5 and kq>=Fraction(ap*q,2)
                for mu in range(1,ap*ap//3+3):
                    numer=kq*(kq-1)-mu*q*(q-1)
                    f=numer//kq
                    for lam in {max(0,f),max(0,f+1)}:
                        delta=kq*(kq-lam-1)-mu*q*(q-1)
                        assert 2*ap*ap*abs(delta)>=kq
                        assert 4*a*abs(delta)>=d
                        counts['modal_arithmetic_gap_checks']+=1
    # Limiting zero-template profiles: finite exact rational histograms of
    # bounded integral original-degree offsets. This is a regression, not the
    # proof of completeness (which is the elementary unit-gap argument).
    for r in range(-5,6):
        for s in range(r,6):
            for num in range(21):
                p=Fraction(num,20); mean=(1-p)*r+p*s
                levels={Fraction(3,2)-mean-v for v,w in [(r,1-p),(s,p)] if w>0}
                if not levels or min(levels)<0 or max(levels)>1: continue
                positive={x for x in levels if x>0}
                if len(positive)!=1: continue
                assert r==0 and s==1 and p==Fraction(1,2)
                counts['balanced_zero_template_profiles']+=1
    return dict(sorted(counts.items()))

if __name__=='__main__':
    print(json.dumps(audit(),indent=2,sort_keys=True))
