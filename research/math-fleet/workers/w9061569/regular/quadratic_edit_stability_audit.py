"""Exact new all-additions audit; depends on the preceding affine audit."""
import itertools as it
import json
import random
import numpy as np
try:
    from affine_edit_stability_audit import affine, graph_edges
except ModuleNotFoundError:
    from erdos552_affine_edit_stability_audit import affine, graph_edges

rng = random.Random(55211)

def free(A):
    assert np.array_equal(A,A.T) and not A.diagonal().any()
    seen=np.zeros_like(A,dtype=bool)
    for row in A:
        v=np.flatnonzero(row)
        i,j=np.triu_indices(len(v),1)
        assert not seen[v[i],v[j]].any()
        seen[v[i],v[j]]=True

def charge(C,A,V,I,q,U,H):
    k=int(C[0].sum()); h=q-k
    groups={z:[] for z in H}; deleted=set(); added=0
    for u in U:
        for w in np.flatnonzero((C[u]==1)&(A[u]==0)):
            if w!=u: deleted.add((u,int(w)))
        for z in np.flatnonzero((A[u]==1)&(C[u]==0)):
            assert z in H
            groups[z].append(u); added+=1
    l=len(U); b=len(H); d=len(deleted)
    assert added>=l+d
    used=set(); charged=set(); missing=0
    for z,group in groups.items():
        for u,v in it.combinations(group,2):
            pair=tuple(sorted((u,v))); assert pair not in used; used.add(pair)
            x,y=V[u]; a,s=V[v]
            w=((x+a)*pow(2,-1,q)%q,x*a*pow(2,-1,q)%q)
            if w not in I: missing+=1; continue
            w=I[w]; assert w!=z and w!=u and w!=v
            assert C[u,w] and C[v,w]
            options=[p for p in [(u,w),(v,w)] if p in deleted]
            assert options
            p=options[0]; assert p not in charged; charged.add(p)
    assert 2*missing<=k*h and len(charged)<=d
    assert 2*len(used)<=2*(added-l)+k*h
    assert added**2<=b*(3*added-2*l+k*h)
    if h>=1: assert l*l<=b*(l+k*h)
    return dict(l=l,b=b,e=added,d=d,pairs=len(used),charged=len(charged),missing=missing)

def check(q,X,A):
    V,I,C=affine(q,X); k=len(X); h=q-k; N=k*q
    free(A)
    U=set(np.flatnonzero(C.diagonal())); good={u for u in U if A[u].sum()>=k}
    T=np.flatnonzero(np.any(A!=C,axis=1)); t=len(T)
    dt=C[:,T].sum(axis=1); P=k-h-4
    H=set(np.flatnonzero(2*dt>=P))
    b=len(H); m=len(good); l=len(good-H)
    all_groups=set(np.flatnonzero(((A-C)>0)[sorted(good)].any(axis=0)))
    generic=charge(C,A,V,I,q,good,all_groups)
    light=charge(C,A,V,I,q,good-H,H)
    assert m*m<=b*(3*m+k*h)
    lhs=int(((q*dt-t)**2).sum()); assert lhs*N<=q**3*(t*N-t*t)
    if k>=4*(h+4):
        if t<=N//8: assert b*k<=32*t
        assert m*m<=32*(h+3)*t
    return dict(q=q,k=k,t=t,m=m,b=b,large_threshold=k>=4*(h+4),small_t=8*t<=N,all=generic,light=light)

def repair_control(q):
    X=tuple(range(q-1)); V,I,C=affine(q,X)
    U=list(np.flatnonzero(C.diagonal()))
    u,v=next((u,v) for u,v in it.combinations(U,2) if (C[u]&C[v]).any())
    w=int(np.flatnonzero(C[u]&C[v])[0]); assert w not in (u,v)
    z1,z2=[z for z in range(len(V)) if z not in U and z!=w and not C[u,z] and not C[v,z]][:2]
    A=C.copy(); np.fill_diagonal(A,0)
    for z in (z1,z2): A[z,:]=0; A[:,z]=0
    A[u,w]=A[w,u]=0
    for a,b in [(u,z1),(v,z1),(u,z2)]: A[a,b]=A[b,a]=1
    r=check(q,X,A)
    assert r['m']>=2 and r['large_threshold'] and r['small_t']
    assert r['light']['charged']>=1 and r['light']['pairs']>=1
    return r

def scalar():
    cases=0; strict=0
    for M in range(1,25):
        for l in range(M+1):
            for e in range(l,l+40):
                z=3*e-2*l+M
                assert (l+M)*e*e-l*l*z==(e-l)*(l*(2*M-l)+(e-l)*(l+M))>=0
                b=(e*e+z-1)//z
                assert l*l<=b*(l+M)
                strict+=e>l
                for j in (0,b//2,b):
                    assert (l+j)**2<=b*(3*(l+j)+M); cases+=1
    return dict(cases=cases,excess_cases=strict)

if __name__=='__main__':
    out=[]
    for q,k in [(5,2),(5,4),(7,4),(11,4),(13,6),(19,6)]:
        A=np.zeros((q*k,q*k),dtype=np.int64)
        for i,j in graph_edges(q,k): A[i,j]=A[j,i]=1
        for _ in range(12):
            p=rng.sample(range(q*k),q*k)
            out.append(check(q,tuple(range(k)),A[np.ix_(p,p)]))
    partial=[repair_control(q) for q in (43,59,71)]
    totals={key:sum(r['all'][key] for r in out) for key in ('e','d','pairs','charged','missing')}
    print(json.dumps(dict(regular_controls=len(out),totals=totals,partial_controls=partial,scalar=scalar(),passed=True),indent=2,sort_keys=True))
