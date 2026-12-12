#!/usr/bin/env python3
"""Exact integer checks of the fifth-moment ledger and finite spectral bounds."""
import json
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
import sympy as sp

C=Counter()

def polarity(p):
    pts=[(1,i,j) for i in range(p) for j in range(p)]+[(0,1,i) for i in range(p)]+[(0,0,1)]
    v=np.array(pts,dtype=np.int64)
    a=((v@v.T)%p==0).astype(np.int64)
    np.fill_diagonal(a,0)
    return a

def trace(a): return int(np.trace(a))
def power_sums(poly, upto=5):
    a=list(map(int,poly.all_coeffs())); assert a[0]==1
    n=len(a)-1; s=[n]
    for k in range(1,upto+1):
        if k<=n: s.append(-sum(a[j]*s[k-j] for j in range(1,k))-k*a[k])
        else: s.append(-sum(a[j]*s[k-j] for j in range(1,n+1)))
    return s

def check(A, factor=False):
    n=len(A)
    if not n: return
    A=A.astype(np.int64); I=np.eye(n,dtype=np.int64); J=np.ones((n,n),dtype=np.int64)
    g=A.sum(axis=1); d=int(g.min()); D=int(g.max()); A2=A@A
    if (A2-np.diag(g)).max()>1: return
    L=J+np.diag(g-1)-A2
    assert np.all((L==0)|(L==1)) and not trace(L)
    ell=L.sum(axis=1); b=(A*L).sum(axis=1)
    tau=trace(A@A2); H=int(np.sum(A*(L@L)))
    s1=int(g.sum()); s2=int(g@g)
    a4=trace(A2@A2); a5=int(np.sum((A@A2)*A2))
    assert a4==2*s2-s1 and tau==s1-int(b.sum())
    assert a5==n*s1+2*(s2-s1)-2*int(g@ell)-2*int((g-1)@b)+H
    # For each induced leave neighborhood, ordered internal degree sum m:
    # C4-free codegrees give m^2 <= k*m+k^2*(k-1).
    H2=0
    for v in range(n):
        vs=np.flatnonzero(L[v]); k=len(vs)
        m=int(A[np.ix_(vs,vs)].sum()); H2+=m
        assert m*m<=k*m+k*k*(k-1)
        if m>k: assert (m-k)**2<=k**3
        C['leave_neighborhood_checks']+=1
        C['positive_leave_neighborhoods']+=m>0
    assert H==H2
    B=2*A+I; B2=B@B; B3=int(np.sum(B*B2)); B5=int(np.sum((B@B2)*B2))
    assert B3==n+12*s1+8*tau
    assert B5==n+40*s1+80*tau+80*a4+32*a5
    C['graphs']+=1; C['irregular']+=d!=D; C['positive_H']+=H>0; C['triangle_rich']+=s1>0 and 2*tau>=s1
    if d==D:
        k=n-1-d*(d-1); h=n-d*d; q=4*d+1; T1=n-(2*d+1); T3=B3-(2*d+1)**3; T5=B5-(2*d+1)**5
        assert T3-q*T1==8*tau+4*d*(2*h-d)
        assert T5-2*q*T3+q*q*T1==32*H-16*d*h*(2*h-d)
        assert T1*T5-T3*T3==T1*(32*H-16*d*h*(2*h-d))-(T3-q*T1)**2
        C['regular_ledgers']+=1
        C['negative_signed_variance']+=T1>0 and T1*T5-T3*T3<0
        C['nearest_band_regular']+=n in (d*d+d//2,d*d+d//2+1)
    if factor:
        # A nonzero irreducible factor of charpoly(B) is nonsplit over Q(b^2)
        # exactly when it is even. Newton sums are exact.
        factors=sp.factor_list(sp.Matrix(B.tolist()).charpoly().as_poly())[1]
        sums=[0]*6
        for f,mult in factors:
            ps=power_sums(f); even=all(int(coef)==0 for (exp,),coef in f.terms() if exp%2)
            if even:
                assert all(ps[j]==0 for j in (1,3,5)); C['nonsplit_factor_checks']+=1
            else:
                for j in (1,3,5): sums[j]+=mult*ps[j]
                C['split_factor_checks']+=1
        assert (sums[1],sums[3],sums[5])==(n,B3,B5)

for g in nx.graph_atlas_g():
    if len(g): check(nx.to_numpy_array(g,dtype=np.int64),factor=True)
for g in [nx.petersen_graph(),nx.hoffman_singleton_graph(),nx.cycle_graph(8),nx.complete_bipartite_graph(1,15)]:
    check(nx.to_numpy_array(g,dtype=np.int64),factor=True)
for p in [3,5,7,11,13,17,19]:
    a=polarity(p); check(a,factor=p<=5)
    # actual irregular controls obtained by deleting an edge
    b=a.copy(); i,j=np.argwhere(b)[0]; b[i,j]=b[j,i]=0; check(b)

# Explicit even nearest-band bounds: H <= N*d^2/4; M^2 <= 11d;
# qbar <= 13d. No floating-point square roots are needed.
for d in range(144,10001,2):
    for eta in [0,1]:
        n=d*d+d//2+eta; k=n-1-d*(d-1); t=n-2*d-1
        assert t>0 and t<=n and k>=0
        rem=F(d*d,4)-k
        assert rem>=0 and rem**2>=k**3
        assert (d-1)**2>=40*d
        assert (4*d+1)*t+8*n*d+8*d*eta<=13*d*t
        C['finite_thresholds']+=1

# Exact two-sector and signed-cost checks on rational sample moments.
for a in range(1,16):
    for b in range(a+1,17):
        for u in range(-3,4):
            for v in range(-3,4):
                for q in (2,7,13):
                    t=u+v; t3=a*u+b*v; t5=a*a*u+b*b*v
                    assert t5-2*q*t3+q*q*t==(a+b-2*q)*(t3-q*t)-(a-q)*(b-q)*t
                    assert t*t5-t3*t3==t*(t5-2*q*t3+q*q*t)-(t3-q*t)**2
                    C['two_sector_checks']+=1
for x in range(-20,21):
    for y in range(0,31):
        for r in range(y,31):
            assert -r*max(-x,0)<=x*y
            C['signed_cost_checks']+=1
print(json.dumps({'passed':True,'counts':dict(sorted(C.items()))},indent=2,sort_keys=True))
