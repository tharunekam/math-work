#!/usr/bin/env python3
"""Exact controls for middle-label connectivity and balanced-cut identities.
Full hollow high-mean saturated graphs are not assumed to exist.
Polarity controls retain loops, and atlas graphs supply partial leave-label data.
"""
import json, random
from itertools import combinations
from collections import Counter
import numpy as np
import networkx as nx
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

rng=random.Random(5522311)
counts=Counter(); orders={}; examples={}
def rank(A): return DomainMatrix.from_Matrix(Matrix(A.tolist())).rank()
def det3(a):
    return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
        -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
        +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))

def cuts(X,Y,R,subsets,full=False,A=None,L=None,a=None):
    m=R.shape[0]; h=Y.shape[0]; t=Y.sum(0); Z=Y.T@X
    assert np.all(Z<=1) and not np.any(Z*R)
    assert np.array_equal(Z@R.T,t[:,None]-Y.T@Y)
    counts['rectangular_identity_entries']+=m*m
    if full:
        c=R.shape[1]; U=(X.sum(0)==a)
        nonhighU=(A[h:,:h].sum(1)==a)
        j=nonhighU.astype(np.int64)@A[h:,h+m:]
        high_nonzero=Y.sum(1)==2
        q=high_nonzero.astype(np.int64)@X
        assert np.all(q+j==a)
        counts['low_label_budget_checks']+=c
        counts['positive_nonhigh_U_budget']+=int((j>0).sum())
        for b,c0 in combinations(range(m),2):
            mu=int(R[b]@R[c0]); yy=int(Y[:,b]@Y[:,c0])
            assert mu<=2*a-1-max(int(t[b]),int(t[c0]))+yy<=a
            counts['parallel_capacity_checks']+=1
            if mu==a:
                assert t[b]==t[c0]==a and yy==1
                counts['parallel_equality_controls']+=1
    for subset in subsets:
        b=len(subset);mask=np.zeros(m,dtype=np.int64);mask[list(subset)]=1
        rc=R.T@mask==1;yc=Y@mask==1; e=int(rc.sum());y=int(yc.sum());cross=X@rc.astype(np.int64)
        assert np.array_equal(cross%2,(b-Y@mask)%2)
        dR=R@rc.astype(np.int64); dY=Y.T@yc.astype(np.int64)
        demand=dY if b%2==0 else t-dY
        assert np.all(demand<=Z@rc.astype(np.int64))
        assert np.all(Z@rc.astype(np.int64)<=e-dR)
        counts['local_cut_label_checks']+=m
        counts['partial_two_edge_even_cut_controls']+=int(not full and b%2==0 and e==2)
        counts['positive_local_demand']+=int((demand>0).sum())
        counts['tight_positive_local_bounds']+=int(((demand==e-dR)&(demand>0)).sum())
        if not full:continue
        if b%2==0:
            assert y<=a*e
            if 2<=b<=a+1:
                assert (b-1)*e>=b*(a+1-b)
            assert y<=int(q[rc].sum())==a*e-int(j[rc].sum())
            if e==2:
                assert min(b,m-b)>=a
                u,v=np.flatnonzero(rc); common=int(X[:,u]@X[:,v]); assert common<=1
                assert y==int(X[:,u].sum()+X[:,v].sum())-2*common
                assert np.all((1-U[rc].astype(np.int64))+j[rc]<=common)
                if min(b,m-b)==a:
                    assert y==2*a-2 and common==1 and U[u] and U[v]
                    assert np.all((dR+dY)[mask==int(b<=a+1)]==2)
                counts['two_edge_full_controls']+=1
            counts['global_even_cut_checks']+=1
for D in (5,7,11,13):
    a=(D-1)//2; pts=[(1,x,y) for x in range(D) for y in range(D)]+[(0,1,y) for y in range(D)]+[(0,0,1)]
    P=np.array(pts,dtype=np.int64);loc={v:i for i,v in enumerate(pts)};B=(P@P.T%D==0).astype(np.int64)
    assert np.array_equal(B@B,D*np.eye(len(B),dtype=np.int64)+np.ones_like(B))
    oval=[(1,t,t*t%D) for t in range(D)]+[(0,0,1)];seen=set();accepted=0
    for trial in range(40000):
        mat=[[rng.randrange(D) for _ in range(3)] for _ in range(3)]
        if det3(mat)%D==0:continue
        idx=[]
        for vv in oval:
            w=[sum(vv[i]*mat[i][j] for i in range(3))%D for j in range(3)]
            inv=pow(next(x for x in w if x),-1,D);idx.append(loc[tuple(x*inv%D for x in w)])
        idx=tuple(sorted(idx))
        if idx in seen:continue
        seen.add(idx);ks=B[:,idx].sum(1)
        if not all(ks[i]==2 for i in idx):continue
        H=list(np.flatnonzero(ks==0));M=list(np.flatnonzero(ks==1));C=sorted(set(np.flatnonzero(ks==2))-set(idx));old=H+M+C
        h=len(H);m=len(M);c=len(C)
        assert (h,m,c)==(a*D,D+1,a*D-1)
        A=B[np.ix_(old,old)];X=B[np.ix_(H,C)];Y=B[np.ix_(H,M)];T=B[np.ix_(H,H)]
        if not np.array_equal(T.sum(1),X.sum(1)):continue
        K=B[np.ix_(M,idx)];assert np.all(K.sum(0)==1) and np.all(K.sum(1)==1)
        perm=[idx[int(np.argmax(row))] for row in K];R=B[np.ix_(perm,C)]
        g=A.sum(1);L=np.ones_like(A)+np.diag(g-1)-A@A
        assert np.all((L==0)|(L==1)) and not np.any(np.diag(L))
        assert np.array_equal(L[h:h+m,h+m:],R)
        assert not np.any(L[:h]) and not np.any(L[h:h+m,h:h+m])
        assert np.array_equal(Y+X@R.T,np.ones_like(Y))
        assert np.all(R.sum(0)==2) and np.all(R.sum(1)==2*a-1)
        t=A[:,:h].sum(1);U=t==a
        assert np.all((t==a)|(t==a+1)) and np.array_equal(A[:,h:h+m].sum(1),2*U)
        assert np.all(g[:h]==D+1) and np.all(g[h:h+m]==D) and np.all(g[h+m:]==D-1)
        if m<=8:subs=[s for b in range(1,m) for s in combinations(range(m),b)]
        else:subs=[tuple(sorted(rng.sample(range(m),b))) for b in range(1,m) for _ in range(16)] + [tuple(sorted(rng.sample(range(m),a+1))) for _ in range(120)]
        cuts(X,Y,R,subs,True,A,L,a)
        counts['polarity_controls']+=1;counts['loop_controls']+=int(np.trace(A)>0)
        accepted+=1
        if accepted==10:break
    assert accepted>0;orders[str(D)]=accepted

# Genuine hollow graph controls, partial matching geometry with actual zero-codegree labels.
for G in nx.graph_atlas_g():
    n=len(G)
    if n<4:continue
    A=nx.to_numpy_array(G,dtype=np.int64);P=A@A;g=A.sum(1)
    if np.any((P-np.diag(g))>1):continue
    L=np.ones_like(A)+np.diag(g-1)-P;counts['atlas_C4_free_graphs']+=1
    for m in (2,3,4):
        if m>=n-1:continue
        for M0 in combinations(range(n),m):
            outside=sorted(set(range(n))-set(M0));eligible=[c for c in outside if L[list(M0),c].sum()==2]
            for k in range(1,min(len(eligible),len(outside)-1)+1):
                for C0 in combinations(eligible,k):
                    H0=sorted(set(outside)-set(C0));R=L[np.ix_(M0,C0)];X=A[np.ix_(H0,C0)];Y=A[np.ix_(H0,M0)]
                    # Only retain high rows that satisfy the required matching identity.
                    good=np.flatnonzero(((Y+X@R.T)==1).all(1)&((Y.sum(1)==0)|(Y.sum(1)==2)))
                    if not len(good):continue
                    X=X[good];Y=Y[good];counts['hollow_partial_label_controls']+=1
                    cuts(X,Y,R,[s for b in range(1,m) for s in combinations(range(m),b)])
# Arithmetic sharpness checks for local cut bound and two-edge classification.
for a in range(2,301):
    for b in range(2,a+2,2):
        if b<a: assert b*(a+1-b)>2*(b-1)
        if b==2: assert b*(a+1-b)==2*a-2
        counts['cut_arithmetic_checks']+=1
        if b in (a,a+1):
            for d1 in (a,a+1):
                for d2 in (a,a+1):
                    for common in (0,1):
                        y=d1+d2-2*common
                        if y>2*b-2 or y>2*a:continue
                        if b==a:assert (d1,d2,common,y)==(a,a,1,2*a-2)
                        assert 0<=2*a-y<=2
                        counts['two_edge_arithmetic_controls']+=1
print(json.dumps({'all_checks_passed':True,'counts':dict(sorted(counts.items())),'orders':orders,'scope':'Polarity matrices with old loops; genuine hollow graphs with partial actual leave-label geometry; no full hollow high-mean saturated witness.'},indent=2))
