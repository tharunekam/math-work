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
    m=R.shape[0]; h=Y.shape[0]; cap=int(X.sum(0).max(initial=0))
    for subset in subsets:
        b=len(subset); mask=np.zeros(m,dtype=np.int64);mask[list(subset)]=1
        rc=R.T@mask==1; yc=Y@mask==1
        e=int(rc.sum());y=int(yc.sum());cross=X@rc.astype(np.int64)
        assert np.array_equal(cross%2,(b-Y@mask)%2)
        assert int(cross.sum())<=cap*e
        assert cap*e >= (y if b%2==0 else h-y)
        counts['matching_cut_checks']+=1
        counts['positive_crossings']+=int(e>0 and y>0)
        counts['nonzero_even_cut']+=int(b%2==0 and e>0)
        if not full:continue
        assert cap<=a+1 and e%2==b%2
        assert e>0
        if b%2:assert e>=a-1
        if b%2==0:assert e>=2
        if b<=a+1:assert y>=b*(a+1-b)
        if b==a+1:
            C=R.shape[1]; f=np.zeros(h+m+C,dtype=np.int64);f[h:h+m]=2*mask-1
            af=A@f;assert not np.any(af%2)
            z=np.zeros_like(f);z[:h]=af[:h]//2
            v=af//2-z;w=np.zeros_like(f);w[h+m:]=R.T@f[h:h+m]//2
            vc=np.zeros_like(f);vc[h+m:]=v[h+m:]
            assert np.array_equal(A@(z+v),a*f-w)
            assert np.array_equal(A@w,-z+vc+L@v)
            V=int(v@v);VC=int(vc@vc);W=int(w@w);Z=int(z@z)
            tM=int((A[h:h+m,:h].sum(1)==a+1).sum())
            assert Z+V==a*(a+1) and W==C-e and 2*V==2*y-tM
            assert a*a-1-e+V+VC==-int(v@L@v)
            assert 2*(a*a-1-e+V+VC)<=V*V
            counts['balanced_ledger_checks']+=1
            counts['positive_signed_leave_cost']+=int(-v@L@v>0)
            counts['nonzero_v']+=int(V>0)
            if y==0:
                assert e==a*a-1
                assert np.array_equal(R@w[h+m:],a*f[h:h+m])
                assert np.array_equal(L@w,a*f+(2*a-2)*w)
                assert not np.any(A@(f+2*w)) and not np.any(A[:h,:h]@z[:h])
                E=R.T@R-2*np.eye(C,dtype=np.int64)-L[h+m:,h+m:]
                assert not np.any(E@w[h+m:])
                assert np.all(R@rc.astype(np.int64)==a-1)
                AM=A[h:h+m,h:h+m]
                assert np.array_equal(AM@f[h:h+m],np.zeros(m,dtype=np.int64))
                if not np.any(np.diag(AM)):
                    assert (a+1)%2==0
                    Gm=nx.from_numpy_array(AM)
                    assert all(len(component)%4==0 and len(component)>=8 for component in nx.connected_components(Gm))
                    counts['hollow_middle_two_clique_controls']+=1
                counts['disconnected_Y_controls']+=1
                counts['exact_two_clique_quotient_checks']+=m
                counts['integer_kernel_checks']+=3
                examples.setdefault('disconnected_Y',{'D':2*a+1,'e':e,'y':y,'V':V,'W':W,'Z':Z})
            if V>0 and -v@L@v>0:
                examples.setdefault('positive_ledger',{'D':2*a+1,'e':e,'y':y,'V':V,'VC':VC,'negative_leave_form':int(-v@L@v)})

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
        for b0,c0 in combinations(range(m),2):
            f=np.zeros(len(A),dtype=np.int64);f[h+b0]=1;f[h+c0]=-1
            af=A@f;z=np.zeros_like(f);z[:h]=af[:h];v=af-z
            w=np.zeros_like(f);w[h+m:]=R.T@f[h:h+m]
            vc=np.zeros_like(f);vc[h+m:]=v[h+m:]
            assert np.array_equal(A@(z+v),2*a*f-w)
            assert np.array_equal(A@w,-z+vc+L@v)
            assert not np.any(L[np.ix_(v==1,v==1)]) and not np.any(L[np.ix_(v==-1,v==-1)])
            el=int(L[np.ix_(v==1,v==-1)].sum())
            mu=int(R[b0]@R[c0]);yy=int(Y[:,b0]@Y[:,c0]);ss=int(A[h+b0,h+m:]@A[h+c0,h+m:])
            assert el==2*a-2-mu+yy-ss
            counts['local_label_pair_checks']+=1
            counts['positive_local_leave_edges']+=int(el>0)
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
                    groups={}
                    for i in range(k):groups.setdefault(tuple(R[:,i]),[]).append(i)
                    E=R.T@R-2*np.eye(k,dtype=np.int64)-L[np.ix_(C0,C0)]
                    for group in groups.values():
                        if len(group)<2:continue
                        Q=E[np.ix_(group,group)];t=rank(Q);r=rank(E)
                        assert np.array_equal(Q*Q-3*Q+2*np.ones_like(Q),2*np.eye(len(Q),dtype=np.int64))
                        assert 2*len(group)<=t*(t+1)+2*t+2<=(r+1)*(r+2)
                        counts['actual_parallel_group_checks']+=1

# Pure signed two-distance matrices, including non-full-rank examples.
for k in range(2,17):
    for trial in range(32):
        P=np.zeros((k,k),dtype=np.int64)
        for i,j in combinations(range(k),2):P[i,j]=P[j,i]=rng.randrange(1,3)
        if trial==0:
            # Squared distances of vertices of a cube with only two nonzero distance values (square).
            if k==4:P=np.array([[0,1,2,1],[1,0,1,2],[2,1,0,1],[1,2,1,0]],dtype=np.int64)
        t=rank(P);sq=rank(P*P)
        assert np.array_equal(P*P-3*P+2*np.ones_like(P),2*np.eye(k,dtype=np.int64))
        assert 2*sq<=t*(t+1) and 2*k<=(t+1)*(t+2)
        counts['two_distance_rank_checks']+=1;counts['singular_two_distance_controls']+=int(t<k)

# Exact arithmetic checks for all possible intermediate cut sizes and small crossing budgets.
for a in range(2,301):
    for b in range(1,a+2):
        if a>=10 and 4<=b<=a-2:assert b*(a+1-b)>2*(a+1)
        if b%2:
            y=b*(2*a+2-b); e=max(0,(a*(2*a+1)-y+a)//(a+1))
            assert e>=a-1
        counts['cut_arithmetic_checks']+=1
print(json.dumps({'all_checks_passed':True,'counts':dict(sorted(counts.items())),'orders':orders,'examples':examples,'scope':'Polarity matrices with old loops and exact inherited block identities; genuine hollow graphs with partial actual leave-label geometry; abstract two-distance matrices. No full saturated high-mean hollow witness.'},indent=2))
