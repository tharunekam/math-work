#!/usr/bin/env python3
"""Exact signed middle/low split and dual matching audit; no full hollow witness claimed."""
from collections import Counter
from itertools import combinations
import json, random
import numpy as np
import networkx as nx
rng=random.Random(5522313); counts=Counter(); examples={}
def det3(A):
    return sum(A[0][i]*(A[1][(i+1)%3]*A[2][(i+2)%3]-A[1][(i+2)%3]*A[2][(i+1)%3]) for i in range(3))

def check_cut(A,L,h,m,a,B):
    n=len(A); C=slice(h+m,n); M=slice(h,h+m)
    mask=np.zeros(m,dtype=np.int64); mask[list(B)]=1
    f=np.zeros(n,dtype=np.int64); f[M]=2*mask-1
    t=A[:,:h].sum(1)-a; tau=int(t[M].sum()); tb=int(t[M]@mask)
    ell=a+1-len(B); R=L[M,C]; e=int((R.T@mask==1).sum())
    af=A@f; assert not np.any(af%2); v=af//2; v[:h]=0
    V=int(v@v); VC=int(v[C]@v[C]); S=int(v.sum())
    SM=int(v[M].sum()); SC=int(v[C].sum())
    assert SM==-2*ell-2*tb+tau and 2*SC==-2*(a-1)*ell+2*tb-tau
    assert VC>=abs(SC) and S==SM+SC
    PC=int((v[C]==1).sum()); NC=int((v[C]==-1).sum())
    cost=-int(v@L@v)
    assert cost<=2*PC*NC+4*VC
    assert cost==a*a-1-e+V+VC-(2*a-1)*ell**2
    counts['split_ledger_checks']+=1
    counts['nonzero_middle_sum']+=int(SM!=0)
    counts['nonzero_low_sum']+=int(SC!=0)
    counts['strict_low_capacity']+=int(cost<2*PC*NC+4*VC)
    cross=(A[:,M]@mask==1)&(A[:,M].sum(1)==2)
    rc=R.T@mask==1
    q=A[C,:]@cross.astype(np.int64)
    assert np.all(q%2==(len(B)-rc.astype(np.int64))%2)
    counts['dual_matching_parities']+=len(q)
    counts['positive_odd_dual_controls']+=int((q%2).sum())
    if e==2 and len(B)%2==0:
        counts['full_even_two_cut_controls']+=1
    if cost>0 and SM!=0 and SC!=0:
        examples.setdefault('split_positive_cost',dict(D=2*a+1,b=len(B),e=e,V=V,VC=VC,SM=SM,SC=SC,PC=PC,NC=NC,cost=cost))

for D in (5,7,11,13):
    a=(D-1)//2; pts=[(1,x,y) for x in range(D) for y in range(D)]+[(0,1,y) for y in range(D)]+[(0,0,1)]
    P=np.array(pts,dtype=np.int64); loc={v:i for i,v in enumerate(pts)}
    Q=(P@P.T%D==0).astype(np.int64)
    assert np.array_equal(Q@Q,D*np.eye(len(Q),dtype=np.int64)+np.ones_like(Q))
    oval=[(1,t,t*t%D) for t in range(D)]+[(0,0,1)]; seen=set(); accepted=0
    for trial in range(40000):
        mat=[[rng.randrange(D) for _ in range(3)] for _ in range(3)]
        if det3(mat)%D==0:continue
        idx=[]
        for vv in oval:
            w=[sum(vv[i]*mat[i][j] for i in range(3))%D for j in range(3)]
            inv=pow(next(x for x in w if x),-1,D); idx.append(loc[tuple(x*inv%D for x in w)])
        idx=tuple(sorted(idx))
        if idx in seen:continue
        seen.add(idx); ks=Q[:,idx].sum(1)
        if not all(ks[i]==2 for i in idx):continue
        H=list(np.flatnonzero(ks==0)); M=list(np.flatnonzero(ks==1)); C=sorted(set(np.flatnonzero(ks==2))-set(idx)); old=H+M+C
        h,m,c=len(H),len(M),len(C)
        if (h,m,c)!=(a*D,D+1,a*D-1):continue
        A=Q[np.ix_(old,old)]; g=A.sum(1); L=np.ones_like(A)+np.diag(g-1)-A@A
        t=A[:,:h].sum(1)-a
        if not np.array_equal(A[:,h:h+m].sum(1),2*(1-t)):continue
        if not np.array_equal(A[:h,:h].sum(1),A[:h,h+m:].sum(1)):continue
        assert np.all((L==0)|(L==1)) and not np.any(np.diag(L))
        assert not np.any(L[:h]) and not np.any(L[h:h+m,h:h+m]) and np.all(L[h:h+m,h+m:].sum(0)==2)
        assert np.all((t==0)|(t==1))
        for b in range(1,a+2):
            subs=list(combinations(range(m),b)) if m<=8 else [tuple(sorted(rng.sample(range(m),b))) for _ in range(40)]
            for B in subs:check_cut(A,L,h,m,a,B)
        accepted+=1; counts['polarity_controls']+=1; counts['old_loop_controls']+=int(np.trace(A)>0)
        if accepted==8:break
    assert accepted==8

# Partial genuine hollow dual-matching controls: each original neighbour of x
# contains either zero or two middle labels, and exactly two labels are uncovered.
for G in nx.graph_atlas_g():
    n=len(G)
    if n<4:continue
    A=nx.to_numpy_array(G,dtype=np.int64); P=A@A
    if np.any(P-np.diag(np.diag(P))>1):continue
    counts['hollow_graphs']+=1
    for x in range(n):
        for m in range(2,min(n,7)):
            for M in combinations([i for i in range(n) if i!=x],m):
                cov=P[x,list(M)]; rc=cov==0
                if int(rc.sum())!=2:continue
                N=np.flatnonzero(A[x]); Npairs=A[np.ix_(N,M)]
                if not np.all((Npairs.sum(1)==0)|(Npairs.sum(1)==2)):continue
                counts['hollow_partial_dual_controls']+=1
                for b in range(1,m):
                    for B in combinations(range(m),b):
                        q=int((Npairs[:,B].sum(1)==1).sum()); e=int(rc[list(B)].sum())
                        assert q%2==(b-e)%2
                        counts['hollow_dual_parities']+=1
                        counts['hollow_odd_parities']+=q%2

# Doubled counts avoid all floating point. Check every feasible split in the
# small parameter range, including controls which violate the inherited ledger.
for a in range(2,61,2):
    for tau in range(0,2*a+3,4):
        for tb in range(0,min(a,tau)+1,2):
            P2=a-2-tb; N2=3*a+tb-tau
            if min(P2,N2)<0 or P2%2 or N2%2:continue
            P=P2//2; N=N2//2; SM=tau-2-2*tb; V=P+N; S=P-N
            for PM in range(P+1):
                NM=PM-SM
                if not 0<=NM<=N:continue
                PC=P-PM; NC=N-NM; VC=PC+NC
                assert 4*PC<=2*a-2-tau and 4*NC<=6*a-2-tau
                counts['scalar_split_controls']+=1
                if 2*(a*a-2*a-2+V+VC)<=V*V-S*S and tau<=2*a:
                    assert tau<a-6
                    counts['signed_capacity_survivors']+=1
                if a*a-2*a-2+V+VC<=2*PC*NC+4*VC:
                    assert 0<=4*a*a+32*a+4-(8*a+4)*tau+tau*tau
                    counts['low_capacity_survivors']+=1
for a in range(4,11,2):
    assert not any(4<=tau<a-6 for tau in range(0,2*a+3,4))
    counts['small_even_exclusions']+=1
print(json.dumps({'passed':True,'counts':dict(sorted(counts.items())),'examples':examples,'scope':'Full polarity controls retain old loops; hollow atlas controls test the dual matching parity only. No full hollow almost-balanced two-cut witness.'},indent=2))
