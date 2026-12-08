#!/usr/bin/env python3
"""Exact symbolic and finite-control replay of the plane disjointness proof.
Controls are ordinary affine spaces, NOT Lobachevsky witnesses."""
from itertools import combinations, product
from fractions import Fraction
import numpy as np
import sympy as S
k,n,t=S.symbols('k n t');s=n+1;m=(k-1)*n+k;r=1+n*t;p=t*r/s
b=m*s/k;E=p-b-m*(t-s);c=m-1-(k-1)*b
assert S.cancel(E+c-(t-1)*(n*t-(k-1)*s*s)/s)==0
assert S.cancel(p-t-t*n*(t-1)/s)==0
assert S.cancel(p-1-s*(t-1)-n*(t-1)*(t-s)/s)==0
print('Three rational identities: PASS')

def affine(q,d):
    pts=list(product(range(q),repeat=d)); idx={x:i for i,x in enumerate(pts)}
    def span(a,u,v=None):
        return frozenset(idx[tuple((x+i*y+j*z)%q for x,y,z in zip(a,u,v or (0,)*d))] for i in range(q) for j in (range(q) if v is not None else [0]))
    zero=pts[0];dirs={span(zero,u) for u in pts[1:]}
    lines=set();planes=set();two={span(zero,pts[min(D-{0})],pts[min(F-{0})]) for D,F in combinations(dirs,2)}
    assert all(len(Q)==q*q for Q in two)
    for a in pts:
        for D in dirs:lines.add(span(a,pts[min(D-{0})]))
        for Q in two:
            u=pts[min(Q-{0})];U=span(zero,u);v=pts[min(Q-U)]
            planes.add(span(a,u,v))
    return pts,sorted(lines,key=lambda A:tuple(sorted(A))),sorted(planes,key=lambda A:tuple(sorted(A)))

def check(q,d):
    pts,lines,planes=affine(q,d);v=len(pts);N=len(planes);k=q;m=q*q;s=q+1;n=q;t=(v-k)//(m-k);r=(v-1)//(k-1);p=t*r//s;b=m*s//k
    C=np.array([[int(i in Q) for Q in planes] for i in range(v)],dtype=np.int64)
    B=np.array([[int(L<=Q) for Q in planes] for L in lines],dtype=np.int64)
    A=np.array([[int(i in L) for L in lines] for i in range(v)],dtype=np.int64)
    G=C.T@C;D=(G==0).astype(np.int64);I=np.eye(N,dtype=np.int64);J=np.ones((N,N),dtype=np.int64)
    c=m-1-(k-1)*b;E=p-b-m*(t-s);deg=(v-m)*E//m
    assert np.array_equal(A@B,s*C)
    assert np.array_equal(C@C.T,(p-t)*np.eye(v,dtype=np.int64)+t*np.ones((v,v),dtype=np.int64))
    assert np.array_equal(D,J+c*I-G+(k-1)*(B.T@B))
    assert np.array_equal(D@C.T,E*(1-C.T))
    assert np.all(D.sum(axis=1)==deg)
    assert np.array_equal(B@C.T,(t-1)*A.T+1)
    # Check the exterior Gram bound directly at every fixed plane. Use exact
    # rational PSD verification by symmetric elimination (zero pivots must
    # have zero offdiagonal rows in a PSD matrix).
    lower=Fraction(t-1)*(Fraction(t*n,s)-m*(k-1))
    def psd(M):
        M=[[Fraction(int(z)) for z in row] for row in M]
        for i in range(len(M)):
            a=M[i][i]
            if a<0:return False
            if a==0:
                if any(M[i][j] for j in range(i+1,len(M))):return False
                continue
            for j in range(i+1,len(M)):
                for l in range(j,len(M)):
                    M[j][l]-=M[i][j]*M[i][l]/a
                    M[l][j]=M[j][l]
        return True
    # Affine translations and linear basis changes are transitive on planes;
    # one representative checks the bound in this independent control.
    outside=sorted(set(range(v))-planes[0]);Z=C[np.ix_(outside,np.flatnonzero(D[0]))]
    scale=lower.denominator
    H=scale*(Z@Z.T-(t-m)*np.ones((len(outside),len(outside)),dtype=np.int64))-lower.numerator*np.eye(len(outside),dtype=np.int64)
    assert psd(H)
    if lower>0 and t>=m: assert S.Matrix(Z.tolist()).rank()==len(outside)
    print(f'AG({d},{q}): v={v}, planes={N}, E={E}, degree={deg}, c={c}, exterior lower={lower}; exact matrix checks PASS')
check(3,3)
check(2,4)
# Original research parameter arithmetic, not a constructed geometry.
k,n,t=3,12,91;s=n+1;m=(k-1)*n+k;r=1+n*t;p=t*r//s;b=m*s//k
assert (m,p,p-b-m*(t-s),m-1-(k-1)*b)==(27,7651,5428,-208)
assert Fraction(t-1)*(Fraction(t*n,s)-m*(k-1))==2700
print('Hypothetical 2187-point parameters: exact lower=2700; no existence assertion')
