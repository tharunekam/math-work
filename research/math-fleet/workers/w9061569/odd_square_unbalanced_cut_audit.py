#!/usr/bin/env python3
"""Exact unbalanced-cut and colour-resolved ledger controls.
Full block controls retain polarity loops; hollow atlas controls are partial.
Adapted the polarity-oval sampling from W9061569 label_connectivity_audit.py.
"""
import json, random
from itertools import combinations
from collections import Counter
import numpy as np
import networkx as nx

rng=random.Random(5522312)
counts=Counter(); examples={}; orders={}
def det3(a):
    return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])
        -a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])
        +a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))

def cut_check(X,Y,R,subset,A=None,L=None,a=None):
    m,c=R.shape; h=len(Y); b=len(subset)
    mask=np.zeros(m,dtype=np.int64);mask[list(subset)]=1
    rc=R.T@mask==1; yc=Y@mask==1
    e=int(rc.sum()); y=int(yc.sum()); cross=X@rc.astype(np.int64)
    odd=(y if b%2==0 else h-y)
    assert int((cross%2).sum())==odd
    inc=int(cross.sum()); pair=int((cross*(cross-1)).sum())//2
    assert 0<=inc-odd<=2*pair<=e*(e-1)
    counts['matching_reverse_checks']+=1
    counts['positive_reverse_slack']+=int(inc>odd)
    if e==2:
        assert inc-odd in (0,2)
        counts['two_crossing_controls']+=1
        counts['two_crossing_double_use']+=int(inc-odd==2)
    if A is None:return
    f=np.zeros(h+m+c,dtype=np.int64);f[h:h+m]=2*mask-1
    ell=a+1-b; sf=int(f.sum()); assert sf==-2*ell
    af=A@f;assert not np.any(af%2)
    z=np.zeros_like(f);z[:h]=af[:h]//2
    v=af//2-z;w=np.zeros_like(f);w[h+m:]=R.T@f[h:h+m]//2
    vc=np.zeros_like(f);vc[h+m:]=v[h+m:]
    assert np.max(np.abs(v))<=1
    g=A.sum(1); D=2*a+1
    t=(A[:,:h].sum(1)==a+1).astype(np.int64)
    tm=int(t[h:h+m].sum()); tb=int(t[h:h+m]@mask); et=int(t[h+m:]@rc.astype(np.int64))
    assert inc==a*e+et
    assert np.array_equal(A@(z+v),a*f-w-ell)
    assert np.array_equal(A@w,-z+vc+L@v-ell*(g-D))
    V=int(v@v); VC=int(vc@vc); S=int(v.sum()); cost=-int(v@L@v)
    assert int(z@z)+V==a*(a+1)+ell**2
    assert int(w@w)==c-e
    assert 2*V==2*y-tm+2*ell**2
    assert 2*S==-2*(a+1)*ell-2*tb+tm
    assert a*a-1-e+V+VC-(2*a-1)*ell**2==cost
    assert 2*cost<=V*V-S*S
    assert (et-a*b+tb)%2==0
    counts['full_unbalanced_ledger_checks']+=1
    counts['strictly_unbalanced']+=int(ell!=0)
    counts['positive_signed_leave_cost']+=int(cost>0)
    counts['negative_signed_leave_cost']+=int(cost<0)
    counts['nonzero_signed_sum']+=int(S!=0)
    if ell!=0 and cost>0:examples.setdefault('unbalanced_positive_cost',dict(D=D,b=b,e=e,y=y,ell=ell,V=V,VC=VC,S=S,cost=cost,et=et,tm=tm,tb=tb))
    if e==2 and b%2==0:examples.setdefault('full_two_edge_cut',dict(D=D,b=b,e=e,y=y,ell=ell,V=V,S=S,cost=cost))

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
        h,m,c=len(H),len(M),len(C);assert (h,m,c)==(a*D,D+1,a*D-1)
        A=B[np.ix_(old,old)];X=B[np.ix_(H,C)];Y=B[np.ix_(H,M)]
        if not np.array_equal(A[:h,:h].sum(1),X.sum(1)):continue
        K=B[np.ix_(M,idx)];assert np.all(K.sum(0)==1) and np.all(K.sum(1)==1)
        perm=[idx[int(np.argmax(row))] for row in K];R=B[np.ix_(perm,C)]
        g=A.sum(1);L=np.ones_like(A)+np.diag(g-1)-A@A
        assert np.all((L==0)|(L==1)) and not np.any(np.diag(L))
        assert np.array_equal(L[h:h+m,h+m:],R)
        assert not np.any(L[:h]) and not np.any(L[h:h+m,h:h+m])
        assert np.array_equal(Y+X@R.T,np.ones_like(Y))
        assert np.all(R.sum(0)==2) and np.all(R.sum(1)==2*a-1)
        t=(A[:,:h].sum(1)==a+1).astype(np.int64)
        assert np.array_equal(A[:,:h].sum(1),a+t) and np.array_equal(A[:,h:h+m].sum(1),2*(1-t))
        assert np.all(g[:h]==D+1) and np.all(g[h:h+m]==D) and np.all(g[h+m:]==D-1)
        expected=np.concatenate([np.zeros(h,dtype=np.int64),a-t[h:h+m],2*a-2*t[h+m:]])
        assert np.array_equal(L@t,expected)
        assert np.array_equal(R@t[h+m:],a-t[h:h+m])
        E=R.T@R-2*np.eye(c,dtype=np.int64)-L[h+m:,h+m:]
        assert not np.any(E@t[h+m:]);assert not np.any(E@(1-t[h+m:]))
        counts['colour_vector_checks']+=1;counts['nonempty_both_colours']+=int(0<t[h+m:].sum()<c)
        counts['polarity_controls']+=1;counts['old_loop_controls']+=int(np.trace(A)>0)
        if m<=8:subs=[s for b in range(1,m) for s in combinations(range(m),b)]
        else:subs=[tuple(sorted(rng.sample(range(m),b))) for b in range(1,m) for _ in range(30)]
        for subset in subs:cut_check(X,Y,R,subset,A,L,a)
        accepted+=1
        if accepted==10:break
    assert accepted>0;orders[str(D)]=accepted

# Independent actual hollow graph controls of the reverse matching inequality.
for G in nx.graph_atlas_g():
    n=len(G)
    if n<4:continue
    A=nx.to_numpy_array(G,dtype=np.int64);P=A@A;g=A.sum(1)
    if np.any((P-np.diag(g))>1):continue
    L=np.ones_like(A)+np.diag(g-1)-P;counts['hollow_graph_controls']+=1
    for m in (2,3,4):
        if m>=n-1:continue
        for M in combinations(range(n),m):
            outside=sorted(set(range(n))-set(M));eligible=[c for c in outside if L[list(M),c].sum()==2]
            for k in range(1,min(len(eligible),len(outside)-1)+1):
                for C in combinations(eligible,k):
                    H=sorted(set(outside)-set(C));R=L[np.ix_(M,C)];X=A[np.ix_(H,C)];Y=A[np.ix_(H,M)]
                    good=np.flatnonzero(((Y+X@R.T)==1).all(1)&((Y.sum(1)==0)|(Y.sum(1)==2)))
                    if not len(good):continue
                    counts['hollow_partial_controls']+=1
                    for b in range(1,m):
                        for subset in combinations(range(m),b):cut_check(X[good],Y[good],R,subset)

# Exhaustive small parameter checks and exact large integer thresholds.
for e in range(2,82,2):
    threshold=e**3+2*e**2
    for a in [threshold,threshold+1,threshold*2,10**30+threshold]:
        assert a*a>(e**3+2*e**2-e)*a+e**4+e**3-2*e**2+1
        assert (e+1)*(a-e)>(a+1)*e
        counts['general_threshold_checks']+=1
for a in range(16,301):
    assert a*a>14*a+17
    for b in range(4,a+2,2):
        if b*(a+1-b)<=2*(a+1):
            assert b>=a-1
            if a+1-b!=2:assert b==a+(a%2)
        counts['two_cut_size_checks']+=1
    if a%2==0:
        for tm in range(a+10,2*a+3):
            assert (a+1)*tm>a*a+10*a+14
            counts['two_cut_middle_budget_checks']+=1
print(json.dumps({'all_checks_passed':True,'counts':dict(sorted(counts.items())),'orders':orders,'examples':examples,'scope':'Exact integer polarity deletion controls retain old loops; actual hollow graph controls test partial matching geometry only. No full hollow saturation witness.'},indent=2))
