"""Exact finite checks of same-deficit co-neighbor overlap bounds."""
import json
import itertools
import random
import networkx as nx
import numpy as np


def polarity(q):
    pts=np.array([(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)],dtype=np.int64)
    x,y,z=pts.T
    A=((x[:,None]*z+z[:,None]*x-2*y[:,None]*y)%q==0).astype(np.int64)
    absolute=np.flatnonzero(A.diagonal()); np.fill_diagonal(A,0)
    return A,absolute


def check(A, stats):
    n=len(A)
    if n==0:return
    g=A.sum(1); D=int(g.max()); m=D*(D-1)+1-n
    if m<1 or D<=m+1:return
    B=A@A
    assert not A.diagonal().any() and np.array_equal(A,A.T)
    if (B-np.diag(g)).max()>1:return
    f=D-g; L=1-np.eye(n,dtype=np.int64)-(B-np.diag(g)); ell=L.sum(1)
    S=np.flatnonzero((f==0)&(ell==0)); T=np.flatnonzero(f>0); F=int(f.sum())
    assert np.array_equal(ell,(D-1)*f+A@f-m)
    assert np.all((A@f)[S]==m)
    assert np.all((A@L)[S,:]==(1-A[S,:])*f)
    assert np.all(ell[T]>0)
    if not len(S):return
    stats['graphs_with_isolates']+=1
    stats['isolate_commutator_entries']+=len(S)*n
    # exact row degree sum into the exceptional original-degree class
    s=A[:,S].sum(1); a=A[:,T].sum(1); ns=np.ones(n,dtype=bool);ns[S]=False
    assert int((D-s[T]).sum())==F+int(a[ns].sum())
    for j in range(2,int(f.max())+1):
        U=list(map(int,np.flatnonzero((f==j)&(s>0))))
        if not U:continue
        assert j<=m
        if m<2*j-1:assert len(U)<=1
        stats['nonempty_high_classes']+=1
        stats['high_vertices_seen']+=len(U)
        Bs={}
        for v in U:
            R=[]
            for z in S[A[v,S]>0]:
                block=set(map(int,T[A[z,T]>0]))-{v}
                assert sum(int(f[x]) for x in block)==m-j
                assert not set(R)&block
                R.extend(sorted(block))
            Bs[v]=set(R)
            assert sum(int(f[x]) for x in R)==(m-j)*int(s[v])
        stats['co_neighbor_sets']+=len(U)
        W=sum(sum(int(f[x]) for x in Bs[v]) for v in U)
        I=0; Q=0; bound=0
        for v,w in itertools.permutations(U,2):
            eta=1-int(L[v,w]); Q+=eta
            intersection=sum(int(f[x]) for x in Bs[v]&Bs[w])
            cap=(m-2*j+1-eta)*int(s[v])+j-1+eta
            assert intersection<=cap
            if eta:stats['nonleave_ordered_pair_checks']+=1
            if intersection:stats['positive_overlap_checks']+=1
            I+=intersection;bound+=cap
            stats['ordered_pair_checks']+=1
        assert W*W<=F*(W+I)<=F*(W+bound)
        Uset=set(U); Win=sum(sum(int(f[x]) for x in Bs[v]&Uset) for v in U)
        assert Win<=j*Q
        outside={v:Bs[v]-Uset for v in U}
        Wo=W-Win
        Io=sum(sum(int(f[x]) for x in outside[v]&outside[w]) for v,w in itertools.permutations(U,2))
        assert Wo*Wo<=(F-j*len(U))*(Wo+Io)
        assert Io<=I
        stats['weighted_cauchy_checks']+=2
        if j*j==m and len(U)>1:
            stats['square_threshold_classes']+=1
            if len(stats['square_examples'])<6:stats['square_examples'].append(dict(n=n,D=D,m=m,j=j,high_count=len(U),s_min=min(int(s[v]) for v in U),F=F,Q=Q,W=W,I=I))
        if j*j>m and len(U)>1:stats['above_threshold_classes']+=1


def main():
    keys=['graphs_with_isolates','isolate_commutator_entries','nonempty_high_classes','high_vertices_seen','co_neighbor_sets','nonleave_ordered_pair_checks','positive_overlap_checks','ordered_pair_checks','weighted_cauchy_checks','square_threshold_classes','above_threshold_classes']
    st={k:0 for k in keys};st['square_examples']=[]
    atlas=nx.graph_atlas_g();
    for G in atlas:check(nx.to_numpy_array(G,dtype=np.int64),st)
    rng=random.Random(552); controls=0
    for q in [3,5,7,11,13,17]:
        A,abspts=polarity(q);n=len(A)
        for m in range(1,min(q,9)):
            sets=[list(abspts[:m]), list(np.setdiff1d(np.arange(n),abspts)[:m])]
            sets += [rng.sample(range(n),m) for _ in range(6)]
            for deleted in sets:
                keep=np.ones(n,dtype=bool);keep[deleted]=False
                check(A[np.ix_(keep,keep)],st);controls+=1
    st.update(atlas_considered=len(atlas),polarity_deletion_controls=controls,all_passed=True)
    print(json.dumps(st,sort_keys=True,indent=2))
if __name__=='__main__':main()
