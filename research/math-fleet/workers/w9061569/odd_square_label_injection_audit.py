#!/usr/bin/env python3
"""Exact local matching injection and strengthened cut controls.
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
    # New per-label injection: every odd high row selects a crossing edge.
    # For a fixed original middle neighbour, each crossing edge can be used
    # once at most, and only if it does not bear that middle leave label.
    odd_rows=(cross%2==1).astype(np.int64)
    usage=(Y*odd_rows[:,None]).T@X[:,rc]
    assert np.all(usage+R[:,rc]<=1)
    label_odd=(Y*odd_rows[:,None]).sum(0)
    degree_cross=R[:,rc].sum(1)
    assert np.all(usage.sum(1)>=label_odd)
    assert np.all(label_odd+degree_cross<=e)
    counts['new_local_injection_checks']+=m
    counts['new_tight_local_injections']+=int((label_odd+degree_cross==e).sum())
    counts['new_positive_local_injections']+=int((label_odd>0).sum())
    if b%2==0:
        assert int(label_odd[mask==1].sum())==int(label_odd[mask==0].sum())==y
        assert y<=min(b-1,m-b-1)*e
        counts['new_even_cut_checks']+=1
        if e>0 and y>0 and y==min(b-1,m-b-1)*e:
            counts['new_positive_tight_cut_checks']+=1
            examples.setdefault('tight_positive_cut',dict(m=m,b=b,e=e,y=y))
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
    if b%2==0 and e>0:
        bs=min(b,m-b)
        assert bs+e>=a+2
        assert y>=bs*(a+1-bs)
        counts['new_full_side_bound_checks']+=1
        if e==2:
            assert bs in (a,a+1)
            if bs==a:
                assert y==2*a-2 and et==0 and inc-y==2
                side=mask==int(b==bs)
                assert np.all(label_odd[side]+degree_cross[side]==2)
                assert np.all(t[h:h+m][side]+degree_cross[side]<=1)
                assert tm<=a-4 if a>=6 else True
                counts['new_full_almost_balanced_controls']+=1
    if b==2:
        i,j=subset
        mu=int(R[i]@R[j]); yh=int(Y[:,i]@Y[:,j])
        assert mu+max(int(Y[:,i].sum()),int(Y[:,j].sum()))<=2*a-1+yh
        assert mu<=a
        counts['new_full_parallel_bound_checks']+=1
        counts['new_positive_parallel_bound_checks']+=int(mu>0)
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

# Exact scalar implications of the two-edge almost-balanced budget.
for a in range(2,501,2):
    for et in range(3):
        for eps in range(2):
            y=2*a+et-2*eps
            if y<=2*a-2:
                assert (y,et,eps)==(2*a-2,0,1)
                counts['new_scalar_two_cut_checks']+=1
    if a>=6:
        for tau in range(a-3,2*a+3):
            assert (a-3)*tau>a*a-6*a+6
            counts['new_scalar_colour_exclusions']+=1
print(json.dumps({'all_checks_passed':True,'counts':dict(sorted(counts.items())),'orders':orders,'examples':examples,'scope':'Exact integer polarity deletion controls retain old loops; actual hollow graph controls test partial matching geometry only. No full hollow saturation witness.'},indent=2))
