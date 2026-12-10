#!/usr/bin/env python3
"""Exact controls for the four-class square ledger and improved hub norm."""
import json
from itertools import combinations
import networkx as nx
import numpy as np
from fractions import Fraction as F


def polarity(q):
    pts = np.array([(1,a,b) for a in range(q) for b in range(q)] +
                   [(0,1,b) for b in range(q)] + [(0,0,1)], dtype=np.int64)
    a = ((pts @ pts.T) % q == 0).astype(np.int64)
    np.fill_diagonal(a, 0)
    return a


def audit():
    c = dict(graphs=0, square_profiles=0, top_positive=0,
             general_ledger=0, nonzero_leave_penalty=0, top_cost=0,
             norm_checks=0, nonzero_hub_controls=0, refined_cauchy_checks=0,
             arithmetic_profiles=0, additional_top_exclusions=0,
             threshold_checks=0)
    examples = []
    def check(a):
        n=len(a); g=a.sum(axis=1); p=a@a
        if np.any((p-np.diag(g))>1): return
        c['graphs'] += 1
        D=int(n**.5)
        if D<2 or D*D!=n or D%2 or min(g)<D-1 or max(g)>D+2: return
        c['square_profiles']+=1
        lmat=np.ones_like(a)-np.eye(n,dtype=np.int64)-(p-np.diag(g))
        ell=lmat.sum(axis=1); x=g-D; y=a@x+x-1; z=y+x
        d=int(x.sum()); m=int(np.count_nonzero(x==0)); h=int(np.count_nonzero(x==1)); j=int(np.count_nonzero(x==2)); l=int(np.count_nonzero(x==-1))
        R=int(y@y); Y=int(y.sum()); Q=int((x+1)@lmat@(x+1)); B=R-Y-2*h-(D-2)*(D-1)*j+Q
        assert np.array_equal(y,(D-2)*(1-x)-ell)
        assert int(x@x)==n-m+3*j and int((x**3).sum())==d+6*j
        assert 2*h==n-m+d-3*j
        assert Y==(D+1)*d-m+3*j
        assert R+Q==-(D**2)+(D+1)*m+d*d-(2*D+2)*d-3*(D-1)*j
        assert B==(D+3)*m-2*n+d*d-(3*D+4)*d-(n-1)*j
        assert Q>=0 and B>=0 and n*R>=Y*Y
        c['general_ledger']+=1; c['nonzero_leave_penalty']+=Q>0
        for i in np.flatnonzero(x==2):
            assert 0<=ell[i]<=3 and y[i]*(y[i]-1)>=(D-2)*(D-1)
            c['top_cost']+=1
        if j:
            c['top_positive']+=1
            if D>=6 and len(examples)<5:
                examples.append(dict(D=D,low=l,middle=m,high=h,top=j,delta=d,budget=B))
        if j: return
        S=R-Y-2*h
        for K in (1,2,3,10,100):
            assert K*int(z@z)<=(K+1)*B+K*(K+2)*m-K*(D+2)*d
            c['norm_checks']+=1
        T=[i for i in np.flatnonzero(x==1) if ell[i]==1 and any(lmat[i,k] for k in np.flatnonzero(x==-1))]
        P=sorted({int(np.flatnonzero(lmat[i])[0]) for i in T})
        if P:
            u=a[:,P].sum(axis=1); W=-int(u@z); c['nonzero_hub_controls']+=1
            assert all(u[i]==1 and z[i]==0 for i in T)
            assert W*W<=int(z@z)*(int(u@u)-len(T))
            assert int(u@u)-len(T)<=len(P)*(D+len(P)-2)-len(T)
            c['refined_cauchy_checks']+=1
    for G in nx.graph_atlas_g():
        if G.number_of_nodes(): check(nx.to_numpy_array(G,dtype=np.int64))
    rng=np.random.default_rng(552)
    for D,q in [(4,5),(6,7),(10,11)]:
        a=polarity(q); n=D*D
        for _ in range(200):
            ids=np.sort(rng.choice(len(a),n,replace=False)); check(a[np.ix_(ids,ids)])
    # Exhaust all five-point deletions from the 21-point GF(4) polarity graph.
    pts=[(1,a,b) for a in range(4) for b in range(4)]+[(0,1,b) for b in range(4)]+[(0,0,1)]
    def mul4(a,b):
        p=0
        for _ in range(2):
            if b&1:p^=a
            b>>=1;a<<=1
            if a&4:a^=7
        return p
    a=np.array([[int(i!=j and (mul4(u[0],v[0])^mul4(u[1],v[1])^mul4(u[2],v[2]))==0)
                 for j,v in enumerate(pts)] for i,u in enumerate(pts)],dtype=np.int64)
    for ids in combinations(range(21),16):check(a[np.ix_(ids,ids)])
    # Actual D+2 controls, obtained by selecting subsets of polarity graphs.
    for q,ids in [(5,[0,2,4,6,8,14,16,17,20,22,25,26,27,28,29,30]),
                  (7,[0,2,4,5,6,9,10,11,13,14,15,17,18,21,22,23,24,26,29,31,32,33,35,39,40,41,43,45,49,50,51,52,53,54,55,56])]:
        a=polarity(q); check(a[np.ix_(ids,ids)])
    # Exact arithmetic profiles, not claimed realizable.
    for D in range(6,102,2):
        n=D*D
        for m in range(3*D+1):
            for d in range(0,2*D+1,2):
                for j in range(1,4):
                    if n-m+d-3*j<0 or (n-m+d-3*j)%2: continue
                    h=(n-m+d-3*j)//2; l=n-m-h-j
                    if l<0: continue
                    c['arithmetic_profiles']+=1
                    B0=(D+3)*m-2*n+d*d-(3*D+4)*d
                    B=B0-(n-1)*j
                    if B0>=0 and B<0: c['additional_top_exclusions']+=1
                    if B>=0 and D>=24: assert m>=3*D-8
    # Rational envelope checks: exact at the first threshold and all larger D.
    # Use monotone normalized bounds (1/D only), check endpoint D=10^6.
    for D in (10**6,10**6+2,10**7,10**8,10**10,10**12):
        n=D*D
        for m,w,B,beta,p,zn,W in [(F(204,100),F(1,1000),F(431,10000),F(104,1000),F(39,10),F(45,1000),F(94,100)),
                                 (F(2),F(12,1000),F(362,10000),F(96,1000),F(378,100),F(49,1000),F(963,1000))]:
            assert m*(1+F(3,D))-2+(3+F(4,D))*w+w*w <= B
            assert B/4 <= beta*beta
            assert (1-2*beta)*p > 1+m+B+(1+F(2,D))*w
            assert F(101,100)*B+102*m/D+(1+F(2,D))*w <= zn
            assert 1-B-(m+w+4*p)/D >= W
            assert zn*p*(1+p)<W*W
            c['threshold_checks']+=6
        # For the positive surplus first envelope: delta <= 0.014D.
        assert F(204,100)*(1+F(3,D))-2<=F(4001,100000)
        assert F(4001,100000)<=F(41,1000)
        assert F(4001,100000)<=F(2959,1000)*F(14,1000)
        assert 1-F(4001,100000)-F(914,1000)*F(14,1000)-(F(204,100)+4*F(39,10))/D >= F(94,100)
        c['threshold_checks']+=4
    for D in (10000,10002,10**6,10**12):
        assert F(74,25)*D*(D+3) < 3*D*D-1-F(3,250)*D*(3*D+4)-F(3,250)**2*D*D
        c['threshold_checks']+=1
    return dict(c,positive_controls=examples,passed=True)

if __name__=='__main__': print(json.dumps(audit(),sort_keys=True,indent=2))
