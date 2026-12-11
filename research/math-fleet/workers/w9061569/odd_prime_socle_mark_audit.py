"""Exact modular audit of lifted socle marking and a graph-shaped F5 separation.
Prior marked-trace audit supplies row reduction, pairing and primitive stats.
"""
import json
from itertools import product
import numpy as np
import networkx as nx
try:
    from odd_prime_marked_trace_audit import rank, null, rref, paired, stats
except ImportError:
    from erdos552_marked_trace_audit import rank, null, rref, paired, stats


def lifted(B,g,p,A=None,XZ=None):
    n=len(B); I=np.eye(n,dtype=np.int64)
    X,Z=paired(B,g,p) if XZ is None else XZ
    ids=rref(X,p)[1]; X=X[:,ids]; Z=Z[:,ids]
    out=[]; height_checks=0
    for lam in range(p):
        D=(B-lam*I)%p; Q=I
        for j in range(1,n+1):
            P=D@Q%p; K=null(P,p)
            if not K.shape[1]:break
            # Marked partial root preserves the image filtration of D.
            N=null(K.T@X%p,p)
            assert not np.any(K.T@Z@N%p)
            height_checks+=1
            if rank(D@P%p,p)==rank(P,p):break
            Q=P
    for mu in range(1,(p+1)//2):
        D=(B-mu*mu*I)%p; Q=I
        N0=null(D@X%p,p)
        signs=[(Z+s*mu*X)@N0%p for s in (1,-1)]
        for j in range(1,n+1):
            P=D@Q%p; K=null(P,p)
            if not K.shape[1]:break
            b=rank(K.T@Q@K,p)
            if b:
                N=null(P@X%p,p); old=[]; new=[]; reps=[]
                for sign,U in zip((1,-1),signs):
                    W=(Z+sign*mu*X)@N%p
                    old.append(stats(K,Q,W,p))
                    # Solve D^(j-1) K a = U b and take preimages in ker D^j.
                    H=null(np.hstack((Q@K%p,-U)),p)
                    V=K@H[:K.shape[1]]%p
                    new.append(stats(K,Q,V,p));reps.append(V)
                assert not np.any(reps[0].T@Q@reps[1]%p)
                lo,hi=sum(old[0]),b-sum(old[1]); l2,h2=sum(new[0]),b-sum(new[1])
                assert l2>=lo and h2<=hi
                if A is not None:
                    t=rank(K.T@Q@(A+mu*I)@K,p)
                    assert l2<=t<=h2
                    for V,s in zip(reps,(1,-1)):
                        assert not np.any(Q@(A-s*mu*I)@V%p)
                out.append(dict(lam=mu*mu%p,mu=mu,j=j,b=b,lo=lo,hi=hi,newlo=l2,newhi=h2,old=old,new=new))
            if rank(D@P%p,p)==rank(P,p):break
            Q=P
    return out,height_checks


def traces(rows,p,lo='lo',hi='hi'):
    out={0}
    for r in rows:
        out={(a+r['mu']*r['j']*(2*t-r['b']))%p for a in out for t in range(r[lo],r[hi]+1)}
    return sorted(out)


def block_diag(bs):
    n=sum(map(len,bs));M=np.zeros((n,n),dtype=np.int64);i=0
    for B in bs:M[i:i+len(B),i:i+len(B)]=B;i+=len(B)
    return M


def inverse(H,p):
    n=len(H); I=np.eye(n,dtype=np.int64)
    R,piv=rref(np.hstack((H,I)),p)
    assert piv==list(range(n))
    return R[:,n:]


def separation():
    p=5; I=np.eye(5,dtype=np.int64); S=np.roll(I,1,axis=1); C=I+S
    pts=[x for x in product(range(3),repeat=3) if any(x) and next(y for y in x if y)==1]
    assert len(pts)==13
    F=np.array(pts,dtype=np.int64);M=(F@F.T%3==0).astype(np.int64)
    assert np.array_equal(M@M,3*np.eye(13,dtype=np.int64)+np.ones((13,13),dtype=np.int64))
    R=block_diag([C,C,M]);P=R.T@R;g=R.sum(0)
    assert np.array_equal(g,R.sum(1)) and g.sum()%2==0
    assert np.max(P-np.diag(g))<=1 and np.max(R@R.T-np.diag(g))<=1
    assert np.array_equal(P@np.ones(len(P),dtype=np.int64),R.T@g)
    B=P%5; D=(C.T@C-4*I)%5;Q=D@D%5
    assert np.array_equal(Q,np.ones((5,5),dtype=np.int64))
    assert not np.any(Q@D%5) and rank(D,5)==3 and rank(Q,5)==1
    # Plus square root on the whole primary, then reverse the length-three chain.
    Ap=(2*I+4*D+Q)%5
    e=I[:,0];K=np.column_stack((e,D@e%5,Q@e%5));H=K.T@K%5
    E=K@inverse(H,5)@K.T%5
    assert np.array_equal(E,E.T) and np.array_equal(E@E%5,E) and np.array_equal(E@D%5,D@E%5)
    An=(I-2*E)@Ap%5
    assert np.trace(Ap)%5==0 and np.trace(An)%5==3
    A_mark=block_diag([Ap,Ap,M])%5;A_trace=block_diag([An,An,M])%5
    for A in (A_mark,A_trace):
        assert np.array_equal(A,A.T) and np.array_equal(A@A%5,B)
    assert np.array_equal(A_mark.sum(1)%5,g%5) and np.trace(A_mark)%5==4
    assert np.trace(A_trace)%5==0 and not np.array_equal(A_trace.sum(1)%5,g%5)
    rows,h=lifted(B,g,5,A_mark);old=traces(rows,5);new=traces(rows,5,'newlo','newhi')
    assert old==[0,1,2,3,4] and new==[1,2,3,4]
    assert [(r['lam'],r['j'],r['b'],r['newlo'],r['newhi']) for r in rows]==[(1,1,1,0,0),(4,2,2,0,2),(4,3,2,1,2)]
    return dict(order=23,degrees=g.tolist(),incidence=R.tolist(),gram=P.tolist(),marked_root=A_mark.tolist(),trace_zero_root=A_trace.tolist(),old_trace=old,lifted_trace=new,profile=rows,height_checks=h)


def run():
    counts=dict(graphs=0,irregular=0,primitive_checks=0,height_checks=0,strict_lifted_intervals=0,strict_lifted_radicals=0,actual_nontrivial_jordan_checks=0,actual_lifted_trace_strict=0,synthetic_checks=0,synthetic_strict=0)
    for G in nx.graph_atlas_g():
        if not G:continue
        A=nx.to_numpy_array(G,dtype=np.int64);g=A.sum(0);B=A@A
        if np.max(B-np.diag(g))>1:continue
        counts['graphs']+=1;counts['irregular']+=len(set(g))>1
        for p in (3,5,7):
            rows,h=lifted(B%p,g,p,A%p)
            counts['primitive_checks']+=len(rows);counts['height_checks']+=h
            counts['strict_lifted_intervals']+=sum(r['newlo']>r['lo'] or r['newhi']<r['hi'] for r in rows)
            counts['strict_lifted_radicals']+=sum(sum(q[1] for q in r['new'])>sum(q[1] for q in r['old']) for r in rows)
            counts['actual_nontrivial_jordan_checks']+=sum(r['j']>1 for r in rows)
            counts['actual_lifted_trace_strict']+=traces(rows,p)!=traces(rows,p,'newlo','newhi')
    # Explicit symmetric roots with nontrivial primary chains: choose all basis marks.
    I=np.eye(5,dtype=np.int64);D=(np.roll(I,1,axis=1)+np.roll(I,-1,axis=1)-2*I)%5
    A=(2*I+4*D+D@D)%5; B=A@A%5
    for v in list(I)+list(D)+list(D@D%5):
        v=v.reshape(-1,1)%5; w=A@v%5;X=[];Z=[]
        for _ in range(5):
            X.extend((v,w));Z.extend((w,B@v%5));v,w=B@v%5,B@w%5
        rows,h=lifted(B,np.zeros(5,dtype=np.int64),5,A,(np.hstack(X),np.hstack(Z)))
        counts['synthetic_checks']+=len(rows)
        counts['synthetic_strict']+=sum(r['newlo']>r['lo'] or r['newhi']<r['hi'] for r in rows)
    return dict(counts=counts,separation=separation(),scope='Exact modular graph and synthetic controls; graph-shaped irregular order-23 Gram is disconnected, not a universal forbidden order.')

if __name__=='__main__':
    print(json.dumps(run(),indent=2,sort_keys=True))
