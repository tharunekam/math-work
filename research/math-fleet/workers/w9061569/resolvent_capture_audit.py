#!/usr/bin/env python3
"""Exact rational tests of the two-projection resolvent bound.
Actual integral-spectrum C4-free graphs and separate scalar controls.
No floating-point eigenvalues or approximate PSD tests. Requires networkx/sympy.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json
import networkx as nx
from sympy import Matrix, eye, ones, Rational, trace, zeros


def pair_f(theta, x):
    return 2*(1+theta)/((1+theta)**2-theta**2*x)


def fstr(x): return str(x)


def run():
    counts=Counter(); strict=None; strict_irregular=None; sharp=None; near=[]
    graphs=[(f'atlas-{i}',g) for i,g in enumerate(nx.graph_atlas_g()) if 1<len(g)<=7]
    graphs += [('Petersen',nx.petersen_graph()),('cycle6',nx.cycle_graph(6)),('star9',nx.star_graph(9)),('star16',nx.star_graph(16))]
    for name,G in graphs:
        n=len(G)
        if not nx.is_connected(G): continue
        V=list(G); A=Matrix([[int(G.has_edge(v,w)) for w in V] for v in V]); A2=A*A
        if any(A2[i,j]>1 for i in range(n) for j in range(i)):continue
        counts['connected_c4_free_examined']+=1
        factors=A.charpoly().as_poly().factor_list()[1]
        if any(f.degree()!=1 or not (-f.nth(0)/f.nth(1)).is_Integer for f,m in factors):continue
        roots=sorted(-f.nth(0)/f.nth(1) for f,m in factors)
        I=eye(n); U=zeros(n); emax=None
        for lam in roots:
            E=I
            for other in roots:
                if other!=lam:E=E*(A-other*I)/(lam-other)
            assert E*E==E and A*E==lam*E
            U+=(1 if lam>=0 else -1)*E
            if lam==max(roots):emax=E
        assert U.T==U and U*U==I and U*A==A*U and trace(emax)==1
        g=[G.degree(v) for v in V]; d=min(g)
        counts['actual_integral_spectrum_graphs']+=1
        counts['irregular_integral_graphs']+=len(set(g))>1
        L=ones(n)+Matrix.diag(*[x-1 for x in g])-A2
        for D in sorted(set(g)):
            H=tuple(i for i in range(n) if g[i]==D)
            subsets={H, H[:max(2,len(H)//2)], tuple(i for i in H if sum(L[i,j] for j in range(n))==0)}
            if len(H)<=6: subsets.update(combinations(H,2))
            for H0 in sorted(subsets):
                if len(H0)<2:continue
                h=len(H0)-1
                P=zeros(n)
                for i in H0:
                    for j in H0:P[i,j]=int(i==j)-Rational(1,len(H0))
                assert P*P==P and trace(P)==h
                R=U*P*U; PRP=P*R*P
                m1=trace(PRP)/h;m2=trace(PRP**2)/h
                assert 0<=m1<=1 and m1*m1<=m2<=m1
                T=U*(A2-(D-1)*I)*(I-emax); T2=T*T
                assert T.T==T and U*T==T*U and trace(T2*P)==trace(T2*R)
                E0=trace(T2); old=n*E0; target=trace(T)**2
                assert target<=old
                for theta in (1,5,20):
                    W=I+theta*(P+R); rr=trace(W.inv())
                    aa=(1+theta)**2; bb=theta**2
                    raw=2*(1+theta)*(trace((aa*I-bb*PRP).inv())-Rational(n-h,aa))
                    assert rr==n-2*h+raw
                    counts['exact_projection_pair_resolvents']+=1
                    if m1==1:
                        bound=n-2*h+h*pair_f(theta,Rational(1))
                    else:
                        t=(m1-m2)/(1-m1); w=(m1-t)/(1-t)
                        assert 0<=t<1 and 0<=w<=1
                        assert (1-w)*t+w==m1 and (1-w)*t*t+w==m2
                        bound=n-2*h+h*((1-w)*pair_f(theta,t)+w*pair_f(theta,Rational(1)))
                    assert rr<=bound
                    counts['exact_two_moment_resolvent_caps']+=1
                    counts['two_moment_equalities']+=rr==bound
                    budget=trace(T2*W)*rr; boundbudget=(E0+2*theta*trace(T2*P))*bound
                    assert trace(T2*W)==E0+2*theta*trace(T2*P)
                    assert target<=budget<=boundbudget
                    counts['weighted_cauchy_ledgers']+=1
                    if boundbudget<old:
                        counts['strict_moment_weighted_improvements']+=1
                        example=dict(graph=name,N=n,d=d,D=D,H=list(H0),theta=theta,old=fstr(old),new=fstr(boundbudget),actual=fstr(target),resolvent=fstr(rr),moment_cap=fstr(bound))
                        if target>0 and (strict is None or n>strict['N']):strict=example
                        if target>0 and len(set(g))>1 and (strict_irregular is None or n>strict_irregular['N']):strict_irregular=example
                        if target>0 and n in (d*d+d//2,d*d+d//2+1):near.append(example)
                    if target>0 and budget==target and sharp is None:
                        sharp=dict(graph=name,N=n,D=D,theta=theta,actual=fstr(target),moment_cap=fstr(boundbudget))
    # Hermite identity and exact majorant over a rational grid.
    for theta in (1,2,5,20,50,100):
        aa=F((1+theta)**2);bb=F(theta**2)
        for j in range(21):
            t=F(j,20);den=(aa-bb*t)**2*(aa-bb)
            for i in range(101):
                x=F(i,100);num=(aa-bb*t)*(aa-bb)+bb*(aa-bb)*(x-t)+bb**2*(x-t)**2
                assert (aa-bb*x)*num-den==bb**3*(1-x)*(x-t)**2
                assert 1/(aa-bb*x)<=num/den
                counts['hermite_rational_checks']+=1
    for i in range(1,1000):
        p=F(i,1000);q=p*(1-p);w=p*p/(1-q)
        assert 0<w<1 and (1-w)*q+w==p and (1-w)*q*q+w==p*p*(2-p)
        for theta in (1,5,20,50,100):
            R=1-2*p+p*((1-w)*pair_f(theta,q)+w*pair_f(theta,F(1)))
            assert 0<R<=1
            counts['exact_moment_profiles']+=1
    cases=[]
    for ep,theta,cap in ((F(1,100),20,F(41,100)),(F(1,1000),50,F(161,500)),(F(1,10000),100,F(301,1000))):
        R0=2*ep+pair_f(theta,F(1,4))/3+pair_f(theta,F(1))/6
        K0=F(1,2)+2*ep+theta*ep
        assert K0*R0<cap*cap
        for i in range(1001):
            p=F(1,2)-ep*F(i,1000);q=p*(1-p);w=p*p/(1-q)
            R=1-2*p+p*((1-w)*pair_f(theta,q)+w*pair_f(theta,F(1)))
            K=F(3,2)-2*p+2*theta*p*(F(1,2)-p)
            assert R<=R0 and K<=K0 and K*R<cap*cap
            counts['uniform_near_saturation_checks']+=1
        cases.append(dict(p_min=str(F(1,2)-ep),theta=theta,K_upper=str(K0),R_upper=str(R0),squared_cap_upper=str(K0*R0),strict_cap=str(cap)))
    return dict(counts=dict(sorted(counts.items())),strict_actual_control=strict,strict_irregular_control=strict_irregular,near_band_strict_control=near[:2],sharp_actual_control=sharp,cases=cases,all_passed=True)

if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
