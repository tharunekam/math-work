"""Exact audit: weighted deficit moments and simultaneous projective extension."""
import itertools
import json
from fractions import Fraction
import numpy as np
import networkx as nx


def rank(A, p):
    if p is None:
        a = [[Fraction(int(v)) for v in row] for row in A]
        k = 0
        for j in range(A.shape[1]):
            i = next((i for i in range(k,len(a)) if a[i][j]),None)
            if i is None: continue
            a[k],a[i]=a[i],a[k]
            for i in range(k+1,len(a)):
                if a[i][j]:
                    q=a[i][j]/a[k][j]
                    for l in range(j,A.shape[1]): a[i][l]-=q*a[k][l]
            k+=1
            if k==len(a):break
        return k
    a=A.copy()%p; k=0
    for j in range(A.shape[1]):
        i=np.flatnonzero(a[k:,j])
        if not len(i):continue
        i=k+int(i[0]); a[[i,k]]=a[[k,i]]
        if k+1<len(a):
            mult=a[k+1:,j]*pow(int(a[k,j]),-1,p)%p
            a[k+1:,j:]=(a[k+1:,j:]-mult[:,None]*a[k,j:])%p
        k+=1
        if k==len(a):break
    return k


def polarity(q):
    pts=np.array([(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)],dtype=np.int64)
    x,y,z=pts.T
    C=((x[:,None]*z+z[:,None]*x-2*y[:,None]*y)%q==0).astype(np.int64)
    absolute=np.flatnonzero(C.diagonal())
    np.fill_diagonal(C,0)
    return C,absolute


def check(A, require_furedi=True):
    n=len(A)
    if n==0:return None
    g=A.sum(axis=1); D=int(g.max()); h=D-int(g.min()); m=D*(D-1)+1-n
    if m<1 or h<1 or D<=m+1:return None
    B=A@A; assert np.array_equal(A,A.T) and not A.diagonal().any()
    if (B-np.diag(g)).max()>1:return None
    L=1-np.eye(n,dtype=np.int64)-(B-np.diag(g)); ell=L.sum(1)
    f=D-g; T=f>0; T1=f==1; H=f==0; S=H&(ell==0)
    s=int(S.sum()); t=n-s; b=int(T.sum()); F=int(f.sum()); e=F-b
    F2=int(f@f); F3=int(f@(f*f)); Af=A@f
    x=Af[T]; y=Af[H]-m; X=int(x.sum()+y.sum()); Y=int(y.sum())
    assert np.array_equal(ell,(D-1)*f+Af-m)
    assert (x>=0).all() and (y>=0).all() and (ell[T]>0).all()
    assert X==D*F-F2-m*(n-b)
    moment=F*F+m*F-F3-int(f[T]@x)+h*Y
    assert X*X<=t*(moment-m*m*(n-b))
    a=A[:,T].sum(1); W=int((a[~S]*(a[~S]-1)).sum()//2)
    assert 2*W<=moment-m*m*s
    out=dict(n=n,D=D,m=m,h=h,F=F,e=e,s=s,t=t,W=W,moment_checks=3,partitions=0,rank_budget_checks=0,furedi_checks=0,positive_gap_checks=0)
    if s<=D*e:return out
    zlist=np.flatnonzero(S & (A[:,f>=2].sum(1)==0))
    assert len(zlist)>0
    Ns=A[:,S].sum(1)>0; V1=T1&Ns; bstar=int(V1.sum())
    assert not L[np.ix_(np.flatnonzero(H),np.flatnonzero(Ns))].any()
    assert not L[np.ix_(np.flatnonzero(V1),np.flatnonzero(H))].any()
    u=n-int(Ns.sum()); assert u*(s+D-1)<=(n-s)*(D-1)-s*m
    assert bstar>=F-2*e-u
    # Up to 3 distinct actual isolate partitions per graph.
    for z in zlist[:3]:
        centers=np.flatnonzero((A[z]>0)&T1); assert len(centers)==m
        blocks=[np.flatnonzero(V1 & ((L[i]>0)|(np.arange(n)==i))) for i in centers]
        assert sorted(np.concatenate(blocks))==list(np.flatnonzero(V1))
        Ks=[]; edges=0
        for C in blocks:
            assert (A[np.ix_(C,np.flatnonzero(S))].sum(0)<=1).all()
            K=B[np.ix_(C,C)].copy(); np.fill_diagonal(K,0)
            edges+=int(K.sum()//2); Ks.append(K)
        assert edges<=W
        out['partitions']+=1
        # Verify the actual pruned extension and its C4-freeness by codegree counts.
        for l in sorted({1,2,3,5,max(1,int(D**0.5)),D}):
            remaining=[]; removed=0
            for C,K in zip(blocks,Ks):
                keep=K.sum(1)<l; removed+=int((~keep).sum()); remaining.append((C[keep],K[np.ix_(keep,keep)]))
            assert removed<=2*W//l
            I=[C[K.sum(1)==0] for C,K in remaining]
            nI=sum(map(len,I)); assert len(set(np.concatenate(I)))==nI
            # The new neighborhoods are disjoint and pairwise codegree-free.
            for C in I:
                block=B[np.ix_(C,C)]-np.diag(g[C]); assert not block.any()
            if D>=15:
                assert 2*nI<=D*(m-1)+F
                out['furedi_checks']+=1
                out['positive_gap_checks']+=int(2*bstar>D*(m-1)+F)
            for p in ([None,2,3,5] if n<=50 else [2,3,5]):
                for diag in [np.zeros(n,dtype=np.int64),np.ones(n,dtype=np.int64),f,(np.arange(n)*3+1)%5]:
                    R=sum(rank(np.ones((len(C),len(C)),dtype=np.int64)-L[np.ix_(C,C)]-np.diag(diag[C]),p) for C in blocks)
                    assert bstar-removed-nI<=l*R
                    if D>=15: assert 2*bstar-D*(m-1)-F<=2*(2*W//l)+2*l*R
                    out['rank_budget_checks']+=1
    out['bstar']=bstar
    out['extension_gap']=2*bstar-D*(m-1)-F
    return out


def main():
    small=[]; controls=[]; n_atlas=0
    for G in nx.graph_atlas_g():
        n_atlas+=1
        if len(G)==0:continue
        A=nx.to_numpy_array(G,dtype=np.int64)
        a=check(A)
        if a is not None:small.append(a)
    for q in [5,7,11,13,17,19]:
        A,abspts=polarity(q); n=len(A)
        for m in [1,2,3,4]:
            for kind in ['absolute','nonabsolute']:
                deleted=abspts[:m] if kind=='absolute' else np.setdiff1d(np.arange(n),abspts)[:m]
                keep=np.ones(n,dtype=bool);keep[deleted]=False
                a=check(A[np.ix_(keep,keep)])
                assert a is not None
                a['construction']=f'PG(2,{q}) delete {m} {kind}'; controls.append(a)
    fields=['moment_checks','partitions','rank_budget_checks','furedi_checks','positive_gap_checks']
    out={'atlas_graphs_considered':n_atlas,'atlas_qualifying_graphs':len(small),'controls':controls,'totals':{k:sum(a[k] for a in small+controls) for k in fields},'all_passed':True}
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__=='__main__':main()
