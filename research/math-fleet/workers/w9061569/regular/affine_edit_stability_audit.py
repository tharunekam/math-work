"""Exact finite checks of affine edit stability. Python 3, numpy."""
import itertools as it
import json
import random
import numpy as np

rng = random.Random(552)

def affine(q, X):
    V = list(it.product(X, range(q)))
    idx = {v:i for i,v in enumerate(V)}
    x, y = np.array(V, dtype=np.int64).T
    C = ((y[:,None]+y[None,:]-x[:,None]*x[None,:])%q==0).astype(np.int64)
    return V, idx, C

def paths(q, X, p, r):
    x,y = p; u,v = r
    delta=(x*u-y-v)%q
    assert delta and p!=r
    out=[]
    for a in X:
        if a==u: continue
        b=(x+delta*pow((a-u)%q,-1,q))%q
        if b not in X: continue
        w=(a,(x*a-y)%q); z=(b,(u*b-v)%q)
        if len({p,w,z,r})<4: continue
        out.append((w,z))
    return out

def check_template(q,X,full):
    k=len(X); h=q-k; N=k*q
    V,I,C=affine(q,X)
    if N<=400:
        B=C@C
        assert np.array_equal(B.diagonal(),np.full(N,k))
        assert (B-np.diag(B.diagonal())).max()<=1
    assert (C.sum(axis=1)==k).all() and C.trace()==k
    nonedges=[(i,j) for i in range(N) for j in range(i+1,N) if not C[i,j]]
    sample=nonedges if full else rng.sample(nonedges,min(1600,len(nonedges)))
    minpaths=N; strict=0; count=0
    for i,j in sample:
        pp=paths(q,X,V[i],V[j]); p,r=V[i],V[j]
        assert len({w for w,z in pp})==len({z for w,z in pp})==len(pp)
        # Independent brute-force walk count by matrix neighborhoods.
        brute={(V[a],V[b]) for a in np.flatnonzero(C[i]) for b in np.flatnonzero(C[j]) if C[a,b] and len({i,a,b,j})==4}
        assert set(pp)==brute
        assert len(pp)>=k-h-4
        minpaths=min(minpaths,len(pp)); strict+=len(pp)>0; count+=len(pp)
    U=[i for i in range(N) if C[i,i]]; witnesses=set(); missing=0
    for i,j in it.combinations(U,2):
        x,y=V[i]; u,v=V[j]; a=(x+u)*pow(2,-1,q)%q; b=x*u*pow(2,-1,q)%q
        assert (a,b) not in witnesses; witnesses.add((a,b))
        common=set(np.flatnonzero(C[i]) ) & set(np.flatnonzero(C[j]))
        if a in X: assert common=={I[(a,b)]}
        else: assert not common; missing+=1
    assert 2*missing<=k*h
    variance=0
    for _ in range(40):
        T=rng.sample(range(N),rng.randrange(N+1)); t=len(T)
        dt=C[:,T].sum(axis=1)
        lhs=int(np.sum((q*dt-t)**2))
        # sum(d_T - t/q)^2 <= q(t-t^2/N); clear denominators q^2 N.
        assert lhs*N<=q**3*(t*N-t*t)
        variance+=1
    return dict(q=q,k=k,h=h,order=N,nonedges_checked=len(sample),positive_path_checks=strict,paths_enumerated=count,min_paths=minpaths,uniform_lower=k-h-4,loop_pairs=len(witnesses),missing_witnesses=missing,variance_checks=variance)

# Genuine small graph from degree-preserving switch search; the graph itself is
# checked from scratch. No reliance on the heuristic search for certification.
G20=[(12,9),(10,4),(3,2),(10,16),(7,5),(3,10),(14,0),(5,16),(17,19),(0,18),(14,6),(7,4),(6,13),(14,4),(8,13),(12,4),(1,15),(2,19),(19,6),(5,11),(8,17),(13,3),(9,3),(16,18),(1,9),(7,14),(8,18),(15,9),(17,18),(1,6),(10,13),(2,0),(19,1),(0,15),(2,11),(15,5),(11,12),(16,11),(7,17),(8,12)]

def sidon(m,k):
    def rec(s, used):
        if len(s)==k: return s
        for x in range(s[-1]+1,m):
            new=[d for a in s for d in ((x-a)%m,(a-x)%m)]
            if len(set(new))==len(new) and not set(new)&used:
                r=rec(s+[x],used|set(new))
                if r is not None:return r
        return None
    return rec([0],set())

def graph_edges(q,k):
    n=q*k
    if k==2:return [(i,(i+1)%n) for i in range(n)]
    if (q,k)==(5,4):return G20
    m=n//2;s=sidon(m,k);assert s is not None
    return [(i,m+(i+a)%m) for i in range(m) for a in s]

def actual(q,k):
    n=q*k; X=tuple(range(k));V,I,C=affine(q,X); U=set(np.flatnonzero(C.diagonal()))
    A0=np.zeros_like(C)
    for i,j in graph_edges(q,k): A0[i,j]=A0[j,i]=1
    assert not A0.diagonal().any() and (A0.sum(axis=1)==k).all()
    B=A0@A0;assert (B-np.diag(B.diagonal())).max()<=1
    result=dict(q=q,k=k,order=n,relabelings=0,added_edges=0,positive_path_checks=0,destroyed_paths=0,assigned_pairs=0,present_witnesses=0,missing_witnesses=0,finite_inequalities=0)
    for _ in range(12):
        perm=rng.sample(range(n),n); A=A0[np.ix_(perm,perm)]
        T=set(np.flatnonzero(np.any(A!=C,axis=1))); t=len(T);dt=C[:,sorted(T)].sum(axis=1)
        assert U<=T
        P=k-(q-k)-4; H=set(np.flatnonzero(2*dt>=P))
        added=[(i,j) for i in range(n) for j in range(i+1,n) if A[i,j] and not C[i,j]]
        for i,j in added:
            pp=paths(q,X,V[i],V[j]);assert len(pp)<=dt[i]+dt[j];assert {i,j}&H
            for w,z in pp:
                a,b=I[w],I[z];assert not (A[i,a] and A[a,b] and A[b,j]);assert a in T or b in T
            result['positive_path_checks']+=bool(pp);result['destroyed_paths']+=len(pp)
        # Pack all loops by a randomly chosen added neighbor, not just U\H.
        # This stronger witness counting step does not require the high threshold.
        groups={}
        for i in sorted(U):
            opts=list(np.flatnonzero((A[i]==1)&(C[i]==0)));assert opts
            groups.setdefault(rng.choice(opts),[]).append(i)
        seen=set();miss=0;hit=0;pair_count=0
        for z,S in groups.items():
            for i,j in it.combinations(S,2):
                pair_count+=1; x,y=V[i]; u,v=V[j]; w=((x+u)*pow(2,-1,q)%q,x*u*pow(2,-1,q)%q)
                assert w not in seen;seen.add(w)
                if w not in I:miss+=1
                else:
                    a=I[w];assert a!=z and a in T;hit+=1
        assert hit<=t and 2*miss<=k*(q-k)
        assert 2*pair_count<=2*t+k*(q-k)
        assert k*k<=len(groups)*(k+2*t+k*(q-k))
        if k>=4*(q-k+4):assert k**3<=128*(q-k+3)*t*t
        result['relabelings']+=1;result['added_edges']+=len(added);result['assigned_pairs']+=pair_count;result['present_witnesses']+=hit;result['missing_witnesses']+=miss;result['finite_inequalities']+=1
    return result

def scalar():
    cases=0; large=0; small=0
    for h in range(0,12):
        for k in [4*(h+4),4*(h+4)+1,100,1000,10000]:
            if k<4*(h+4):continue
            for t in [k,2*k,5*k,k*k//64,k*k//16,k*k//8]:
                if t<k:continue
                for b in sorted({0,1,k//4,k//2,k,32*t//k}):
                    if b*k>32*t:continue
                    if 2*b>=k:large+=1
                    elif (k-b)**2<=b*(k+2*t+k*h):small+=1
                    else:continue
                    assert k**3<=128*(h+3)*t*t;cases+=1
    return dict(cases=cases,large_high=large,small_high=small)

if __name__=='__main__':
    templates=[]
    for q,k in [(5,4),(7,6),(11,8),(13,12),(17,16),(23,20),(29,28),(43,42)]:
        X=tuple(sorted(rng.sample(range(q),k)));templates.append(check_template(q,X,q<=11))
    controls=[actual(q,k) for q,k in [(5,2),(5,4),(7,4),(11,4),(13,6),(19,6)]]
    print(json.dumps(dict(templates=templates,actual=controls,scalar=scalar(),passed=True),indent=2,sort_keys=True))
