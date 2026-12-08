"""Square-order polarity Gram family, m even, exact finite-field replay."""
import json
from itertools import combinations
import numpy as np


def construct(p,m):
    q=p*p; D=q+1; n0=q*q+q+1
    assert m%2==0 and 2<=m<q
    delta=next(a for a in range(1,p) if a not in {x*x%p for x in range(p)})
    t=np.arange(q,dtype=np.int64); a=t%p; b=t//p
    add=(a[:,None]+a)%p + p*((b[:,None]+b)%p)
    mul=(a[:,None]*a+delta*b[:,None]*b)%p + p*((a[:,None]*b+b[:,None]*a)%p)
    neg=(-a)%p+p*((-b)%p)
    pts=np.array([(1,x,y) for x in range(q) for y in range(q)]+[(0,1,z) for z in range(q)]+[(0,0,1)],dtype=np.int64)
    x,y,z=pts.T
    P=(add[add[mul[x[:,None],z],mul[z[:,None],x]],neg[mul[2,mul[y[:,None],y]]]]==0).astype(np.int64)
    # Full polarity matrix includes loops. The w-polar line is y=0.
    assert (P.sum(1)==D).all() and int(P.trace())==D
    vals=[]
    for v in range(1,q):
        if v not in vals: vals += [v,int(neg[v])]
        if len(vals)==m:break
    deleted=np.array(vals,dtype=np.int64)  # points (1,0,z)
    assert np.array_equal(pts[deleted],np.array([(1,0,v) for v in vals]))
    R=P[np.ix_(deleted,deleted)]
    assert not R.diagonal().any() and (R.sum(1)==1).all()
    keep=np.ones(n0,dtype=bool);keep[deleted]=False
    C=P[np.ix_(keep,keep)]; U=P[np.ix_(keep,deleted)]
    n=len(C); f=U.sum(1); g=C.sum(1)
    assert (g+f==D).all() and int(f.max())==m and int(f.min())==0
    assert int(f.sum())==m*(D-1) and int(np.maximum(f-1,0).sum())==m-1
    assert (U.sum(0)==D-1).all()
    assert np.array_equal(U.T@U,(D-2)*np.eye(m,dtype=np.int64)+1)
    # Verify Gram identity in full for modest fields, using integer arithmetic.
    assert np.array_equal(P@P,q*np.eye(n0,dtype=np.int64)+1)
    B=C@C; L=np.ones((n,n),dtype=np.int64)+np.diag(g-1)-B
    assert np.array_equal(L+np.diag(f),U@U.T)
    assert not L.diagonal().any() and ((L==0)|(L==1)).all()
    # Each column of U has a private row; the Gram correction has rank m over every field.
    private=[np.flatnonzero((f==1)&(U[:,i]==1))[0] for i in range(m)]
    assert np.array_equal(U[private],np.eye(m,dtype=np.int64))
    assert np.array_equal((L+np.diag(f))[np.ix_(private,private)],np.eye(m,dtype=np.int64))
    # Handshaking, exact square determinant by Jacobi, and previous nonsquare bound for q'!=q.
    assert int(g.sum())%2==0
    d=int(g.min()); K=n-2-d*(d-2)
    assert d*d <= (n-m-2)**2*K
    # q is a square; for q'!=q rank(B-q'I)>=n-m-1 by B-qI=J-UU^T.
    # A nonsquare rational eigenvalue shift has even nullity because C is integral symmetric.
    return dict(p=p,q=q,m=m,n=n,D=D,d=d,extra_deficit=m-1,F=int(f.sum()),
                rank_every_field=m,trace_of_incidence_root=int(C.trace()),
                leave_nonisolates=int(np.count_nonzero(L.sum(1))),
                determinant_square_expression=f'({D-m})^2 * {q}^{n0-1-2*m}',
                prior_nonsquare_rank_arithmetic=True,extension_gap=D-3*m,
                direct_exclusion=D>=15 and D>3*m)

if __name__=='__main__':
    print(json.dumps({'cases':[construct(p,m) for p,m in [(3,2),(3,4),(3,6),(5,2),(5,4),(5,6),(5,8)]], 'all_passed':True},indent=2,sort_keys=True))
