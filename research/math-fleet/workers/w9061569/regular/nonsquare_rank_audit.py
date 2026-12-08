"""Exact checks of the nonsquare bulk-rank obstruction. No floating point."""
import itertools, json, math
import numpy as np
from fractions import Fraction


def rank(a):
    a = [[Fraction(int(x)) for x in row] for row in a]
    n, m = len(a), len(a[0]); k = 0
    for j in range(m):
        i = next((i for i in range(k,n) if a[i][j]), None)
        if i is None: continue
        a[k],a[i]=a[i],a[k]
        pivot=a[k][j]
        for i in range(k+1,n):
            if a[i][j]:
                f=a[i][j]/pivot
                for l in range(j,m): a[i][l]-=f*a[k][l]
        k+=1
        if k==n: break
    return k


def check_graph(A):
    n=len(A); g=A.sum(1); d=int(min(g)); B=A@A
    assert np.array_equal(A,A.T) and not np.diag(A).any()
    assert np.max(B-np.diag(g))<=1
    K=n-2-d*(d-2)
    if d<2 or d*d<=K: return 0
    count=0
    for q in range(2, max(K,2)+2):
        if math.isqrt(q)**2==q: continue
        r=rank(B-q*np.eye(n,dtype=np.int64))
        assert (n-r)%2==0
        assert r>=2 and (r-1)**2*K>=d*d
        count+=1
    return count


def polarity(q):
    pts=[(1,y,z) for y in range(q) for z in range(q)]+[(0,1,z) for z in range(q)]+[(0,0,1)]
    P=np.array(pts,dtype=np.int64); x,y,z=P.T
    C=((x[:,None]*z+z[:,None]*x-2*y[:,None]*y)%q==0).astype(np.int64)
    assert int(np.trace(C))==q+1 and np.all(C.sum(1)==q+1)
    assert np.array_equal(C@C,q*np.eye(len(C),dtype=np.int64)+1)
    return C,pts


def finite_family(q,h,materialize=True):
    n=q*q+q+1; d=q+1-h; K=n-2-d*(d-2)
    assert 1<=h<q and q%2 and math.isqrt(q)**2!=q
    assert (d+max(0,h-2))**2<=n-d
    out=dict(q=q,h=h,n=n,d=d,K=K,rank_upper=5,excluded=(d*d>K and d*d>16*K))
    if materialize:
        C,pts=polarity(q); v=pts.index((0,1,0)); leaves=[i for i in range(n) if C[v,i] and i!=v and C[i,i]==0][:h]; assert len(leaves)==h
        A=C.copy(); A[v,leaves]=A[leaves,v]=0; g=A.sum(1); B=A@A
        assert min(g)==d and sum(g)%2==0 and np.trace(A)==q+1
        assert np.array_equal(np.diag(B),g) and np.max(B-np.diag(g))<=1
        r=rank(B-q*np.eye(n,dtype=np.int64)); assert r<=5
        out['rank_exact']=r
        # All walk moment identities follow symbolically from symmetry and g=A1.
        # A few literal integer controls, using Python ints to avoid overflow.
        B=B.astype(object); g=g.astype(object); v0=np.ones(n,dtype=object); u=g.copy()
        for j in range(5):
            v1=B@v0; assert g@u==sum(v1); v0=v1; u=B@u
    return out


def main():
    census=checks=eligible=0
    for n in range(1,7):
        pairs=list(itertools.combinations(range(n),2))
        for bits in range(1<<len(pairs)):
            A=np.zeros((n,n),dtype=np.int64)
            for i,(a,b) in enumerate(pairs):
                if bits>>i&1:A[a,b]=A[b,a]=1
            B=A@A
            if np.max(B-np.diag(np.diag(B)))>1:continue
            census+=1; t=check_graph(A); checks+=t; eligible+=bool(t)
    positives=[]
    for q in [3,5,7]:
        C,_=polarity(q); A=C-np.diag(np.diag(C)); n=len(A); d=int(min(A.sum(1))); K=n-2-d*(d-2)
        r=rank(A@A-q*np.eye(n,dtype=np.int64))
        assert (n-r)%2==0
        if d*d>K:assert (r-1)**2*K>=d*d
        positives.append(dict(q=q,n=n,d=d,K=K,rank_exact=r,hypotheses=d*d>K))
    examples=[finite_family(q,h) for q,h in [(5,2),(7,3),(11,3)]]
    # Large rows are symbolic rank certificates, not materialized matrices.
    for h in range(3,9):
        q=2
        # Find the first sufficiently large prime by exact trial division.
        for q in range(2*h+1,10000,2):
            if any(q%p==0 for p in range(2,math.isqrt(q)+1)):continue
            row=finite_family(q,h,False)
            if row['excluded']:
                examples.append(row);break
        else:raise AssertionError('no exclusion')
    print(json.dumps(dict(c4free_labelled=census,eligible_graphs=eligible,rank_checks=checks,actual_polarity_controls=positives,prescribed_candidates=examples),indent=2))

if __name__=='__main__':main()
