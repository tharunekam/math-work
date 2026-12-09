"""Exact row and global excess-deficit checks on actual C4-free graphs."""
import json
import random
import networkx as nx
import numpy as np


def polarity(q):
    pts=np.array([(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)],dtype=np.int64)
    x,y,z=pts.T
    A=((x[:,None]*z+z[:,None]*x-2*y[:,None]*y)%q==0).astype(np.int64)
    absolute=np.flatnonzero(A.diagonal()); np.fill_diagonal(A,0)
    return A,absolute


def check(A,st):
    n=len(A)
    if n==0:return
    g=A.sum(1); D=int(g.max()); m=D*(D-1)+1-n
    if m<1 or D<=m+1:return
    B=A@A; off=B-np.diag(g)
    assert not A.diagonal().any() and np.array_equal(A,A.T)
    if off.max()>1:return
    f=D-g; L=1-np.eye(n,dtype=np.int64)-off; ell=L.sum(1)
    T=np.flatnonzero(f>0); S=np.flatnonzero((f==0)&(ell==0)); s=len(S); b=len(T)
    F=int(f.sum()); e=F-b; F2=int(f@f)
    assert np.array_equal(ell,(D-1)*f+A@f-m)
    assert np.all(ell[T]>0)
    assert np.all((A@f)[S]==m)
    assert np.all((A@L)[S,:]==(1-A[S,:])*f)
    v=A[:,S].sum(1)
    Z=int((D-v[T]).sum())
    LT=L[np.ix_(T,T)]; l=LT.sum(1); fT=f[T]
    E=LT@(fT-1)
    B_S=A[:,S]@A[S,:]
    weights=(B_S-np.diag(v))@f
    assert np.array_equal(weights[T],(m-fT)*v[T])
    assert not np.any((B_S>0)&(L>0))
    assert np.all(LT@fT<=F-fT-weights[T])
    good=v[T]>0; bad=int((~good).sum()); h=int(f.max()); C=2*(D-1)-m
    # A deficient vertex with a neighbour in S has no maximum-degree leave neighbour.
    H=np.flatnonzero(f==0)
    assert not L[np.ix_(T[good],H)].any()
    assert np.array_equal(l[good],ell[T[good]])
    assert np.all(l[good]>=(D-1)*fT[good]-m)
    assert np.all(E[good]<=F-m*D+m+(m-fT[good])*(D-v[T[good]]))
    assert np.all(E<=F-m*D+m+m*(D-v[T]))
    assert int(E.sum())==int((fT-1)@l)
    exact_lower=int(((fT[good]-1)*((D-1)*fT[good]-m)).sum())
    e_good=int((fT[good]-1).sum())
    upper=b*(F-m*D+m)+m*Z
    assert C*e_good<=exact_lower<=int(E.sum())<=upper
    assert D*bad<=Z
    assert C*(e-(h-1)*bad)<=upper
    assert D*C*e<=D*upper+C*(h-1)*Z
    st['eligible_graphs']+=1;st['row_checks']+=b
    st['positive_excess_rows']+=int((E>0).sum())
    if e_good>0:
        st['nonvacuous_global_checks']+=1
        example=dict(N=n,D=D,m=m,s=s,b=b,F=F,e=e,Z=Z,lower=C*e_good,upper=upper,weighted_lower=exact_lower,good_extra=e_good,bad=bad)
        if m>=5:st['nonvacuous_m_ge_5']+=1
        if len(st['examples'])<8 or (m>=5 and not any(x['m']>=5 for x in st['examples'])):st['examples'].append(example)
    if s>0:st['graphs_with_isolates']+=1
    if e_good>0:
        st['high_deficit_vertices']+=int(((fT>=2)&good).sum())


def main():
    st={k:0 for k in ['eligible_graphs','row_checks','positive_excess_rows','nonvacuous_global_checks','nonvacuous_m_ge_5','graphs_with_isolates','high_deficit_vertices']};st['examples']=[]
    atlas=nx.graph_atlas_g()
    for G in atlas:check(nx.to_numpy_array(G,dtype=np.int64),st)
    rng=random.Random(552);controls=0
    for q in [3,5,7,11,13,17]:
        A,abspts=polarity(q);n=len(A)
        for m in range(1,min(q,9)):
            sets=[list(abspts[:m]),list(np.setdiff1d(np.arange(n),abspts)[:m])]
            sets += [rng.sample(range(n),m) for _ in range(6)]
            for deleted in sets:
                keep=np.ones(n,dtype=bool);keep[deleted]=False
                check(A[np.ix_(keep,keep)],st);controls+=1
    st.update(atlas_considered=len(atlas),polarity_deletion_controls=controls,all_passed=True)
    print(json.dumps(st,sort_keys=True,indent=2))
if __name__=='__main__':main()
