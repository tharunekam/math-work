"""Exact finite audit of the all-field diagonal-completion resonance bound."""
from itertools import combinations
from fractions import Fraction
import json
import numpy as np


def rank(M, p=None):
    if p is None:
        A=[[Fraction(int(x)) for x in row] for row in M]
        n=len(A); k=0
        for j in range(n):
            i=next((i for i in range(k,n) if A[i][j]),None)
            if i is None: continue
            A[k],A[i]=A[i],A[k]
            for i in range(k+1,n):
                if A[i][j]:
                    q=A[i][j]/A[k][j]
                    for l in range(j,n): A[i][l]-=q*A[k][l]
            k+=1
            if k==n: break
        return k
    A=M.copy()%p; n=len(A); k=0
    for j in range(n):
        a=np.flatnonzero(A[k:,j])
        if len(a)==0: continue
        i=k+int(a[0]); A[[i,k]]=A[[k,i]]
        if k+1<n:
            mult=(A[k+1:,j]*pow(int(A[k,j]),-1,p))%p
            A[k+1:,j:]=(A[k+1:,j:]-mult[:,None]*A[k,j:])%p
        k+=1
        if k==n: break
    return k


def check(A, large=False):
    n=len(A); g=A.sum(1); D=int(max(g)); d=int(min(g)); B=A@A
    assert np.array_equal(A,A.T) and not np.diag(A).any()
    if np.max(B-np.diag(g))>1:return None
    L=1-np.eye(n,dtype=np.int64)-(B-np.diag(g))
    ell=L.sum(1); lam=int(max(ell)); t=int(np.count_nonzero(ell)); Z=ell==0
    S=Z&(g==D); s=int(S.sum()); m=D*(D-1)+1-n
    W=(A[:,S].sum(1)>0); u=n-int(W.sum())
    many=n-t>D+1
    if many:
        assert D%2==0 and s>=n-t-1 and s>0 and m>=0
        assert np.all(L[g==D][:,W]==0)
        assert u*(s+D-1)<= (n-s)*(D-1)-s*m
        assert (t+1)*(D-1+m)>=n*m
        # Actual geometric positive controls with any upper bound C on t.
        for C in range(t,n-D-1):
            assert u*(n-C+D-2)+n*m<=(C+1)*(D-1+m)
    # Arbitrary (not necessarily constant) diagonal completions of L.
    diags=[np.zeros(n,dtype=np.int64), np.ones(n,dtype=np.int64), g-1,
           (np.arange(n,dtype=np.int64)**2+3*np.arange(n))%7-3]
    fields=[2,3,5] if large else [None,2,3,5]
    rr=[]
    for diagonal in diags:
        M=L+np.diag(diagonal)
        for p in fields:
            r=rank(M,p); C=(lam+1)*r
            assert t<=C
            if C<n-D-1:
                assert many and D%2==0 and m>=0
                assert n*m<=(C+1)*(D-1+m)
                assert u*(n-C+D-2)<=(C+1)*(D-1+m)-n*m
            rr.append(r)
    return dict(n=n,d=d,D=D,leave_max=lam,nonisolates=t,max_degree_isolates=s,
                projective_deficit=m,cover_size=u,many_isolates=many,
                rank_checks=len(rr),min_rank=min(rr),strong_branch_checks=sum((lam+1)*r<n-D-1 for r in rr))


def polarity(q):
    pts=[(1,y,z) for y in range(q) for z in range(q)]+[(0,1,z) for z in range(q)]+[(0,0,1)]
    P=np.array(pts,dtype=np.int64); x,y,z=P.T
    A=((x[:,None]*z+z[:,None]*x-2*y[:,None]*y)%q==0).astype(np.int64)
    np.fill_diagonal(A,0)
    return A


def main():
    census=eligible=rankchecks=many=nonzero=strong=0
    # All labelled graphs through order 6; only rank-test positive minimum degree >=2.
    for n in range(1,7):
        pairs=list(combinations(range(n),2))
        for bits in range(1<<len(pairs)):
            A=np.zeros((n,n),dtype=np.int64)
            for i,(a,b) in enumerate(pairs):
                if bits>>i&1:A[a,b]=A[b,a]=1
            B=A@A
            if np.max(B-np.diag(np.diag(B)))>1:continue
            census+=1
            if min(A.sum(1))<2:continue
            row=check(A); assert row is not None
            eligible+=1; rankchecks+=row['rank_checks']; many+=row['many_isolates']; nonzero+=row['many_isolates'] and row['projective_deficit']>0;strong+=row['strong_branch_checks']
    controls=[]
    for q in [3,5,7,11,13,17]:
        A=polarity(q)
        # Delete zero, one, or two vertices, leaving positive minimum degree.
        for m in [0,1,2]:
            row=check(A[m:,m:],large=q>=7); row['q']=q;row['deleted']=m;controls.append(row)
    # Exact arithmetic at the selected Ramsey lower-boundary orders.
    parameter_checks=0
    for k in range(1,21):
        for d in range((k+1)**2+2,(k+1)**2+202):
            if (d+k+1)%2!=1:continue
            n=d*d+(2*k+1)*d+k*k; lam=(2*k+2)*d+k*k-1
            assert (n-1)//(d-1)==d+2*k+2 and lam+1<=(2*k+3)*d
            for D in range(d,d+2*k+3):
                m=D*(D-1)+1-n
                assert n-D-1>=d*d//2
                if D%2==0 and m>=0:
                    assert D>=d+k+2 and m>=2*d and D-1<=2*d
                    assert n*m*3*(2*k+3)>=d*(lam+1)*(D-1+m)+3*(2*k+3)*(D-1+m)
                parameter_checks+=1
    print(json.dumps(dict(parameter_checks=parameter_checks,c4free_labelled=census,eligible=eligible,rank_checks=rankchecks,
                          many_isolates_controls=many,nonzero_deficit_controls=nonzero,strong_branch_checks=strong,
                          polarity_controls=controls),indent=2))

if __name__=='__main__':main()
