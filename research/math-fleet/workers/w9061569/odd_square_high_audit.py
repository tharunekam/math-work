#!/usr/bin/env python3
"""Exact integer controls for the odd-square high-class saturation ledger."""
import json, random
from itertools import combinations
from math import isqrt
from collections import Counter
import numpy as np

def polarity(q):
    pts=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
    B=np.array([[int((u[0]*v[2]+u[2]*v[0]-2*u[1]*v[1])%q==0) for v in pts] for u in pts],dtype=np.int64)
    keep=np.flatnonzero(np.diag(B)==0)
    np.fill_diagonal(B,0)
    return B,keep

def greedy(n,rng):
    rows=[0]*n; edges=list(combinations(range(n),2));rng.shuffle(edges)
    for u,v in edges:
        # Adding uv creates a 4-cycle iff a length-three simple path already joins them.
        if any((rows[w]&rows[v]) for w in range(n) if rows[u]>>w&1):continue
        rows[u]|=1<<v;rows[v]|=1<<u
    return np.array([[r>>i&1 for i in range(n)] for r in rows],dtype=np.int64)

def audit():
    c=Counter();controls={};rng=random.Random(552)
    def check(A,label):
        N=len(A);D=isqrt(N);a=(D-1)//2;h0=D*a
        assert D>=3 and D%2 and D*D==N
        assert np.array_equal(A,A.T) and not np.any(np.diag(A))
        g=A.sum(1);P=A@A;L=np.ones_like(A)-np.eye(N,dtype=np.int64)-P+np.diag(g)
        assert np.all((L==0)|(L==1))
        H=g>D;M=g==D;h=int(H.sum());m=int(M.sum());j=h0-h;E=int((g[H]-D-1).sum())
        t=A[:,H].sum(1);r=np.maximum(a-t,0);B=int(((t-a)*(t-a-1)).sum());leave=int(L[np.ix_(H,H)].sum())
        assert j>=0 and (D-1)*E+B+leave==j*(D+j)
        c['graphs']+=1;c['ledger_checks']+=1;c['positive_high_surplus']+=E>0;c['positive_leave']+=leave>0;c['positive_rounding_defect']+=B>0
        delta=int(g.sum()-D*N)
        assert delta<=m-D-2*j+E
        assert (delta%2)==1
        assert int((r*(r+1)).sum())<=B
        assert np.all((A@r)[M]>=j)
        c['middle_deficit_checks']+=m
        if h==h0:
            assert E==B==leave==0
            T=t==a+1;U=~T
            assert int(T.sum())==h0 and not np.any(A[np.ix_(M,T)])
            assert m<=D+1
            c['exact_saturation']+=1;c['saturation_nonempty_middle']+=m>0
            if label.startswith('conic') or (m>0 and 'saturated_middle' not in controls):controls[label if label.startswith('conic') else 'saturated_middle']={'D':D,'h':h,'middle':m,'mean_surplus':delta,'degrees':dict(sorted(Counter(map(int,g)).items()))}
            if delta>=0:
                assert m==D+1 and delta==1 and np.all(g[~(H|M)]==D-1)
                assert np.array_equal(A[:,M].sum(1),2*U)
                assert not np.any(L[H])
                assert np.array_equal(L.sum(1),(D-2)*(D+1-g))
                c['exact_high_mean_boundary']+=1
        if j>=1 and E==j:
            c['saturated_positive_budget']+=1
            assert B+leave==j*(j+1)
            if int(r.max())>=j:
                assert int(r.max())==j and np.count_nonzero(r)==1
                w=int(np.argmax(r));assert np.all(A[w,M]);assert m<=g[w]-t[w]
                c['single_deficit_branch']+=1
            else:
                if j==1:assert m==0
                else:assert 8*m*(j-1)<=j*j*(j+1)**2
                c['distributed_deficit_branch']+=1
            if delta>=0 and D>max(j**3,2*j+1,j*(j+1)+1):raise AssertionError('forbidden saturated budget')
            if 'positive_budget' not in controls:controls['positive_budget']={'D':D,'h':h,'middle':m,'j':j,'E':E,'B':B,'leave':leave,'mean_surplus':delta,'deficits':list(map(int,r[r>0])),'adjacency_rows':[int(sum(int(A[i,k])<<k for k in range(N))) for i in range(N)]}
        # Arbitrary fixed minimum-degree offset: exact pointwise local cap.
        k=max(0,D-int(g.min()))
        for v in np.flatnonzero(H):
            b=int(g[v])-D
            assert (k+1)*int(t[v])<=(k+1-b)*D+b*(k+1)-1
            c['local_cap_checks']+=1
        if D>=4*(k+1)*(k+2) and 32*(k+1)**2*j<=D:
            assert int(g.max())<=D+(k+1)//2
            c['near_saturation_degree_caps']+=1
    for q in (3,5,7,11,13,17,19,23):
        A,keep=polarity(q);base=A[np.ix_(keep,keep)];check(base,f'conic_q{q}')
        edges=list(zip(*np.nonzero(np.triu(base,1))))
        for _ in range(30):
            X=base.copy()
            for u,v in rng.sample(edges,min(len(edges),rng.randrange(1,8))):X[u,v]=X[v,u]=0
            check(X,'edge_deletion')
        for _ in range(40):
            ids=sorted(rng.sample(range(len(A)),q*q));check(A[np.ix_(ids,ids)],'point_deletion')
    for q,D in ((5,3),(7,5),(11,9),(13,11)):
        A,_=polarity(q)
        for _ in range(300):
            ids=sorted(rng.sample(range(len(A)),D*D));check(A[np.ix_(ids,ids)],'larger_plane_deletion')
    for D,count in ((3,4000),(5,1000),(7,100)):
        for _ in range(count):check(greedy(D*D,rng),'greedy')
    # Exhaust all four-point deletions in the 13-point order-three polarity graph.
    A,_=polarity(3)
    for ids in combinations(range(len(A)),9):check(A[np.ix_(ids,ids)],'exhaustive_q3')
    # Check the arithmetic contradiction envelopes (not realizability tests).
    for j in range(1,1001):
        D=max(j**3,2*j+1,j*(j+1)+1)+1
        D+=1-D%2
        assert j*(D+j)<(j+1)*(D-1)
        assert D+j+1>(D+3)//2+2*j
        if j>=2:assert 8*(D+j+1)*(j-1)>j*j*(j+1)**2
        c['parameter_checks']+=1
    for k in range(101):
        D=4*(k+1)*(k+2)+1;j=D//(32*(k+1)**2)
        assert D>=4*(k+1)*(k+2)
        assert 16*(k+1)**2*j*(D+j)<D*D
        c['local_threshold_checks']+=1
    return dict(sorted(c.items()))|{'controls':controls,'passed':True}

if __name__=='__main__':print(json.dumps(audit(),sort_keys=True,indent=2))
