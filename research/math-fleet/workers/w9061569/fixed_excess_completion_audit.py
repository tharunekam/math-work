"""Exact integer regression of G23 fixed-excess completion and sparse defect gap."""
import itertools, json, random
import numpy as np


def polarity(q, poly):
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            a <<= 1
            if a & q: a ^= poly
            b >>= 1
        return r
    pts = [(1,a,b) for a in range(q) for b in range(q)] + [(0,1,a) for a in range(q)] + [(0,0,1)]
    B = np.array([[int(mul(a,d)^mul(b,e)^mul(c,f)==0) for d,e,f in pts] for a,b,c in pts],dtype=np.int64)
    assert np.array_equal(B@B,q*np.eye(len(B),dtype=np.int64)+np.ones_like(B))
    return B, pts.index((1,1,1))


def gap(B, counts):
    n=len(B); d=int(B[0].sum())
    assert n==d*d-d+1 and np.array_equal(B,B.T) and np.all(B.sum(1)==d)
    E=B@B-(d-1)*np.eye(n,dtype=np.int64)-np.ones_like(B)
    assert np.all(E.sum(1)==0) and not np.any(np.diag(E))
    assert np.array_equal(B@E,E@B)
    p_i=np.maximum(E,0).sum(1); p=int(p_i.sum()); S=np.flatnonzero(np.any(E,axis=1)); m=len(S)
    counts['matrix_checks']+=1
    if p==0:
        counts['exact_matrices']+=1
        return p
    counts['nonzero_matrices']+=1
    assert m<=p and d<=2*p
    counts['minimum_nonzero_positive_mass']=min(counts['minimum_nonzero_positive_mass'],p)
    for i in S:
        mask=(B[:,i]==1); mask[S]=False
        mask &= B[:,S[S!=i]].sum(1)==0
        assert not np.any(mask)
        assert d<=2*m-1+p_i[i]<=m+p<=2*p
        counts['supported_row_checks']+=1
    return p


def leave_ledger(A, low, v, counts):
    n=len(A); q=int(A.sum(1).min()); high=~low
    assert n==q*q+q+1 and sum(low)==q+1 and not A[np.ix_(low,low)].any()
    assert np.all(A.sum(1)==q+high.astype(int)) and np.array_equal(A[v].astype(bool),low)
    assert np.all(A[high].sum(1)==q+1)
    dlow=A@low.astype(np.int64)
    assert dlow[v]==q+1 and np.all(dlow[high & (np.arange(n)!=v)]==1)
    P=A@A; off=P.copy(); np.fill_diagonal(off,0)
    p=np.maximum(off-1,0).sum(1); L=(P==0); np.fill_diagonal(L,False)
    assert not L[np.ix_(low,low)].any()
    assert np.array_equal(L.sum(1),np.where(low,q,dlow)+p)
    internal=int(L[np.ix_(high,high)].sum())
    assert internal==int(p[high].sum()-p[low].sum())
    fourtimes=int((off*(off-1)//2).sum()); assert int(p.sum())<=fourtimes and fourtimes%4==0
    bad=(p>0)|(L[:,high].any(1)&high)
    B=A+np.diag(low.astype(np.int64)); E=B@B-q*np.eye(n,dtype=np.int64)-np.ones_like(B)
    assert not np.any(E[high & ~bad]) and not np.any(E[v])
    assert np.maximum(E,0).sum()<=p.sum()+2*int(sum(bad&high))
    counts['leave_ledger_checks']+=1
    counts['positive_leave_error_controls']+=int(p.sum()>0)
    counts['positive_high_high_leave_controls']+=int(internal>0)
    return B


def switch(A, allowed, rng):
    edges=[(i,j) for i,j in itertools.combinations(allowed,2) if A[i,j]]
    for _ in range(10000):
        a,b=rng.choice(edges); c,d=rng.choice(edges)
        if rng.randrange(2): c,d=d,c
        if len({a,b,c,d})!=4 or A[a,c] or A[b,d]: continue
        for i,j in [(a,b),(c,d)]: A[i,j]=A[j,i]=0
        for i,j in [(a,c),(b,d)]: A[i,j]=A[j,i]=1
        return True
    return False


def run():
    counts=dict(matrix_checks=0,exact_matrices=0,nonzero_matrices=0,minimum_nonzero_positive_mass=10**9,supported_row_checks=0,leave_ledger_checks=0,positive_leave_error_controls=0,positive_high_high_leave_controls=0,vertex_and_matching_deletion_controls=0,positive_excess_controls=0,matched_pairs_restored=0,clean_source_vertices=0,unit_class_pair_checks=0,near_hub_checks=0,parameter_controls={})
    rng=random.Random(55223)
    # Exhaustive symmetric binary matrices at d=2, n=3, including loops.
    for bits in itertools.product((0,1),repeat=6):
        B=np.zeros((3,3),dtype=np.int64)
        for (i,j),b in zip(itertools.combinations_with_replacement(range(3),2),bits): B[i,j]=B[j,i]=b
        if np.all(B.sum(1)==2):gap(B,counts)
    # d=3, n=7: exact enumeration by degree-constrained upper triangle recursion.
    n=7; B=np.zeros((n,n),dtype=np.int64); rem=[3]*n
    def matrices(i):
        if i==n:
            assert not any(rem); gap(B,counts); return
        for diag in (0,1):
            k=rem[i]-diag
            if k<0:continue
            for js in itertools.combinations([j for j in range(i+1,n) if rem[j]>0],k):
                B[i,i]=diag
                old=rem[i];rem[i]=0
                for j in js:B[i,j]=B[j,i]=1;rem[j]-=1
                matrices(i+1)
                for j in js:B[i,j]=B[j,i]=0;rem[j]+=1
                rem[i]=old;B[i,i]=0
    matrices(0)
    for q,poly in [(4,7),(8,11),(16,19)]:
        B,v=polarity(q,poly); A=B.copy();np.fill_diagonal(A,0)
        low=np.diag(B).astype(bool); high=np.flatnonzero(~low).tolist()
        assert sum(low)==q+1
        gap(B,counts); leave_ledger(A,low,v,counts)
        # Genuine nonzero four-cycle controls at unchanged degree profile.
        AA=A.copy()
        for _ in range(32):
            assert switch(AA,high,rng)
            BB=leave_ledger(AA,low,v,counts)
            gap(BB,counts)
        start=counts['vertex_and_matching_deletion_controls']
        x0=int(np.flatnonzero(low)[0]); H=set(np.flatnonzero(low))-{x0}
        assert v in np.flatnonzero(A[x0])
        cand=sorted(set(np.flatnonzero(A[x0]))-{v})
        for t in range(4,q+1,2):
            for chosen in [cand[:t-1],cand[-(t-1):]]:
                deleted={x0,*chosen}; keep=sorted(set(range(len(A)))-deleted)
                T0=set(np.flatnonzero(A[x0]))-deleted-{v}
                T=[T0]+[set(np.flatnonzero(A[x]))-deleted for x in chosen]
                W=set(keep)-set.union(H,{v},*T)
                assert len(W)==q*(q-t)
                G0=A[np.ix_(keep,keep)].copy(); idx={x:i for i,x in enumerate(keep)}
                pairs=[]; free=set(W)
                for _ in range(4):
                    choices=[(a,b) for a,b in itertools.combinations(sorted(free),2) if A[a,b]]
                    if not choices:break
                    a,b=rng.choice(choices);pairs.append((a,b));free-={a,b}
                G=G0.copy()
                for k in range(len(pairs)+1):
                    K=set(itertools.chain.from_iterable(pairs[:k]))
                    if k:
                        a,b=pairs[k-1]; G[idx[a],idx[b]]=G[idx[b],idx[a]]=0
                    d=G.sum(1); P=G@G; L=(P==0);np.fill_diagonal(L,False)
                    assert np.max(P-np.diag(d),initial=0)<=1
                    assert np.all((d==q)|(d==q+1))
                    assert int(sum(d==q))==(t+1)*q-t+1+2*k
                    z=G@(d==q).astype(np.int64)-(t+1)*(d==q+1)
                    for S in T:
                        ids=[idx[x] for x in S]
                        assert np.all(G[:,ids].sum(1)<=1)
                        assert np.all(L[np.ix_(ids,ids)] | np.eye(len(ids),dtype=bool))
                        counts['unit_class_pair_checks']+=len(ids)*(len(ids)-1)//2
                    assert not G[np.ix_([idx[x] for x in T0],[idx[x] for x in H])].any()
                    assert np.all(G[np.ix_([idx[x] for x in W],[idx[x] for x in H])].sum(1)==1)
                    counts['near_hub_checks']+=len(W)
                    for a,b in pairs[:k]:
                        assert not G[idx[a],idx[b]]
                        for i,j in [(a,b),(b,a)]:
                            clean=[x for x in W-K if G[idx[i],idx[x]] and z[idx[x]]==1]
                            assert all(L[idx[x],idx[j]] for x in clean)
                            counts['clean_source_vertices']+=len(clean)
                    restored=np.zeros_like(A);restored[np.ix_(keep,keep)]=G
                    for x,S in zip([x0]+chosen,T):
                        for y in S:restored[x,y]=restored[y,x]=1
                    for x in [v]+chosen:restored[x0,x]=restored[x,x0]=1
                    for a,b in pairs[:k]:restored[a,b]=restored[b,a]=1
                    assert np.array_equal(restored,A)
                    assert np.array_equal((restored+np.diag(low.astype(np.int64)))@(restored+np.diag(low.astype(np.int64))),q*np.eye(len(B),dtype=np.int64)+np.ones_like(B))
                    counts['vertex_and_matching_deletion_controls']+=1
                    counts['positive_excess_controls']+=int(k>0)
                    counts['matched_pairs_restored']+=k
        counts['parameter_controls'][q]=counts['vertex_and_matching_deletion_controls']-start
    print(json.dumps(counts,indent=2,sort_keys=True))

if __name__=='__main__':run()
