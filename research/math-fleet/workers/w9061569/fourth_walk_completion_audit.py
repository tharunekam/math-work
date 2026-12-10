import json,itertools
import numpy as np, networkx as nx

def audit(A):
    n=len(A); P=A@A; g=A.sum(1); L=(P==0).astype(np.int64); np.fill_diagonal(L,0)
    assert np.max(P-np.diag(g),initial=0)<=1
    ell=L.sum(1); E=A@L@A; C=L@L; G=A@np.diag(g-1)@A
    rhs=np.outer(g,g)-n+ell[:,None]+ell[None,:]+G-(g[:,None]+g[None,:]-2)*(1-L)
    mask=~np.eye(n,dtype=bool)
    assert np.array_equal((E+C)[mask],rhs[mask])
    checks=int(mask.sum()); codeg=int(((P==1)&mask).sum()); pos=int(((C>0)&(P==1)&mask).sum())
    q=int(g.min()) if n else 0; shift=q*q+q+1-n
    if n and g.max()<=q+1:
        e=g-q; z=A@(g==q).astype(np.int64)-(shift+1)*e
        bound=z[:,None]+z[None,:]-shift+shift*(e[:,None]+e[None,:])+np.outer(e,e)
        W=A@np.diag(e)@A
        m=(P==1)&mask
        assert np.array_equal((E+C)[m],(bound+W)[m])
        return checks,codeg,pos,int(m.sum())
    return checks,codeg,pos,0

def polarity(q,poly):
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            a<<=1
            if a&q:a^=poly
            b>>=1
        return r
    pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    B=np.array([[int(mul(a,d)^mul(b,e)^mul(c,f)==0) for d,e,f in pts] for a,b,c in pts],dtype=np.int64)
    assert np.array_equal(B@B,q*np.eye(len(B),dtype=np.int64)+np.ones_like(B))
    absolute=np.diag(B).astype(bool); A=B.copy(); np.fill_diagonal(A,0)
    v=pts.index((1,1,1)); x0=int(np.flatnonzero(absolute)[0]); H=set(np.flatnonzero(absolute))-{x0}
    cand=sorted(set(np.flatnonzero(A[x0]))-{v})
    cases=0
    for t in range(4,q+1,2):
        for chosen in [cand[:t-1],cand[-(t-1):]]:
            deleted={x0,*chosen}; keep=sorted(set(range(len(A)))-deleted); T0=set(np.flatnonzero(A[x0]))-deleted-{v}; T=[T0]+[set(np.flatnonzero(A[x]))-deleted for x in chosen]
            assert len(T0)==q-t and all(len(S)==q for S in T[1:]); assert len(set.union(H,{v},*T))==len(H)+1+sum(map(len,T))
            G=A[np.ix_(keep,keep)]; assert G.sum(1).min()==q and sum(G.sum(1)==q)==(t+1)*(q-t)+t*t+1
            if t<q: assert all(T)
            restored=np.zeros_like(A); restored[np.ix_(keep,keep)]=G
            for x,S in zip([x0]+chosen,T):
                for y in S:restored[x,y]=restored[y,x]=1
            for x in [v]+chosen:restored[x0,x]=restored[x,x0]=1
            assert np.array_equal(restored,A)
            cases+=1
    return cases

counts=[0]*4; graphs=0; irregular=0
for G in nx.graph_atlas_g():
    if not len(G):continue
    A=nx.to_numpy_array(G,dtype=np.int64); P=A@A
    if np.max(P-np.diag(A.sum(1)))>1:continue
    graphs+=1; irregular+=int(len(set(A.sum(1)))>1)
    counts=[a+b for a,b in zip(counts,audit(A))]
res={'atlas_graphs':graphs,'irregular':irregular,'fourth_walk_checks':counts[0],'codegree_one_checks':counts[1],'positive_common_leave_checks':counts[2],'two_degree_formula_checks':counts[3],'endpoint_polarity_controls':{q:polarity(q,p) for q,p in [(4,7),(8,11),(16,19)]}}
print(json.dumps(res,indent=2,sort_keys=True))
