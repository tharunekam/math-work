"""Exact replay for parity-adjusted incidence and affine looped Gram candidates."""
import json
from itertools import combinations, product
import networkx as nx
import numpy as np


def adjacency(g):
    return nx.to_numpy_array(g, dtype=np.int64)


def c4free(a):
    p=a@a
    return np.max(p-np.diag(np.diag(p)), initial=0)<=1


def audit():
    graphs=checks=sharp=cliques=odd_cliques=0
    examples=[]
    for g in nx.graph_atlas_g():
        n=len(g)
        if not n: continue
        a=adjacency(g)
        if not c4free(a): continue
        graphs+=1
        d=a.sum(axis=1)
        p=a@a
        for mask in range(1,1<<n):
            w=np.array([(mask>>i)&1 for i in range(n)],dtype=np.int64)
            z=a@w; u=int(z.sum()); h=int(w.sum()); v=int(z@z)
            assert int(w@z)%2==0
            if u%n==0 and (u//n)%2 and h%2:
                checks+=1
                gap=v-u*u//n
                assert gap>=2 and gap%2==0
                if gap==2:
                    residual=z-u//n
                    pos=np.flatnonzero(residual==1); neg=np.flatnonzero(residual==-1)
                    assert len(pos)==len(neg)==1 and int(np.count_nonzero(residual))==2
                    assert w[pos[0]]!=w[neg[0]]
                    sharp+=1
                    if len(examples)<4: examples.append(dict(n=n,edges=list(g.edges()),subset=np.flatnonzero(w).tolist(),q=u//n,gap=gap))
            S=np.flatnonzero(w)
            if all(p[i,j]==0 for i,j in combinations(S,2)):
                cliques+=1
                assert u<=n
                if h%2:
                    odd_cliques+=1
                    assert u<n
        # signed integer weights including negative values
        if n<=5:
            for ww in product((-1,0,1),repeat=n):
                w=np.array(ww,dtype=np.int64);z=a@w;u=int(z.sum())
                if u%n==0 and (u//n)%2 and int(w.sum())%2:
                    checks+=1;gap=int(z@z)-u*u//n
                    assert gap>=2 and gap%2==0
                    if gap==2:
                        residual=z-u//n
                        pos=np.flatnonzero(residual==1);neg=np.flatnonzero(residual==-1)
                        assert len(pos)==len(neg)==1 and int(np.count_nonzero(residual))==2
                        assert (int(w[pos[0]])-int(w[neg[0]]))%2==1
                        sharp+=1
    candidates=[]
    for q in (5,7,11,13,17,19,23,29,31):
        for delta in (3,5,7,9):
            k=q-delta
            if k<2:continue
            n=q*k
            x=np.repeat(np.arange(k),q);y=np.tile(np.arange(q),k)
            c=((y[:,None]+y[None,:]-x[:,None]*x[None,:])%q==0).astype(np.int64)
            assert np.array_equal(c,c.T) and np.all(c.sum(axis=1)==k)
            p=c@c
            assert np.all(np.diag(p)==k)
            assert np.max(p-np.diag(np.diag(p)))<=1
            l=np.ones((n,n),dtype=np.int64)+(k-1)*np.eye(n,dtype=np.int64)-p
            assert np.all(l.sum(axis=1)==n-1-k*(k-1)) and np.all(np.diag(l)==0)
            for i in range(k):
                w=(x==i).astype(np.int64)
                assert np.all(c@w==1) and int(w@p@w)==n
                assert int(w.sum())==q and int(w@c@w)==q
                assert int(np.diag(c)[x==i].sum())==1
            # Deleting all loops gives a true C4-free graph, not a graph root of p.
            a=c-np.diag(np.diag(c));assert c4free(a)
            assert sorted(a.sum(axis=1).tolist())==[k-1]*k+[k]*(n-k)
            offsets=[c0 for c0 in range(10) if (k+c0+1)**2<=n<(k+c0+3)**2]
            candidates.append(dict(q=q,k=k,n=n,delta=delta,odd_saturated_cells=k,offsets=offsets))
    # Exact all-offset order arithmetic; large q primality not needed for this arithmetic test.
    order_checks=0
    for c0 in range(101):
        delta=2*c0+3
        for k in (2*(c0+1)**2+2,2*(c0+1)**2+4,10**6):
            n=k*(k+delta)
            assert (k+c0+1)**2<=n<(k+c0+3)**2
            order_checks+=1
    return dict(atlas_graphs=graphs,parity_gap_checks=checks,sharp_checks=sharp,leave_clique_checks=cliques,odd_leave_clique_checks=odd_cliques,sharp_examples=examples,affine_candidates=candidates,affine_candidates_count=len(candidates),all_offset_order_checks=order_checks)

if __name__=='__main__': print(json.dumps(audit(),indent=2,sort_keys=True))
