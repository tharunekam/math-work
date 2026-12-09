#!/usr/bin/env python3
"""Exact finite regression for parity-corrected cuts and affine candidates."""
import json
from itertools import combinations
from math import isqrt
import networkx as nx


def F(m,z):
    a,r=divmod(z,m)
    return m*a*a+(2*a+1)*r


def analyze(rows, actual):
    N=len(rows); g=[r.bit_count() for r in rows]; L=[0]*N
    assert all((rows[i]>>j&1)==(rows[j]>>i&1) for i in range(N) for j in range(i))
    if actual: assert all(not (r>>i&1) for i,r in enumerate(rows))
    for i,j in combinations(range(N),2):
        p=(rows[i]&rows[j]).bit_count()
        assert p<=1
        if p==0: L[i]|=1<<j; L[j]|=1<<i
    return g,L


def small_audit():
    stats=dict(atlas_considered=0,actual_c4_free=0,subset_checks=0,parity_mismatch_checks=0,sharp_plus_two=0,strict_envelope_improvements=0,odd_clique_checks=0)
    sharp=None
    for G in nx.graph_atlas_g():
        stats['atlas_considered']+=1
        n=len(G)
        if n<2: continue
        rows=[sum(1<<v for v in G[u]) for u in range(n)]
        if any((rows[i]&rows[j]).bit_count()>1 for i,j in combinations(range(n),2)): continue
        g,L=analyze(rows,True); stats['actual_c4_free']+=1
        for S in range(1,(1<<n)-1):
            s=S.bit_count(); t=sum(g[i] for i in range(n) if S>>i&1)
            h=[(r&S).bit_count() for r in rows]; sq=sum(v*v for v in h)
            u=sum(h[i] for i in range(n) if S>>i&1)
            eL=sum((L[i]&S).bit_count() for i in range(n) if S>>i&1)//2
            assert sum(h)==t and u%2==0 and sq==t+s*(s-1)-2*eL
            feasible=[v for v in range(0,min(t,s*(s-1))+1,2) if 0<=t-v<=s*(n-s)]
            mn=min(F(s,v)+F(n-s,t-v) for v in feasible)
            assert sq>=F(s,u)+F(n-s,t-u)>=mn>=F(n,t)
            stats['subset_checks']+=1
            if mn>F(n,t): stats['strict_envelope_improvements']+=1
            a,r=divmod(t,n)
            if r==0 and a*s%2:
                stats['parity_mismatch_checks']+=1
                assert sq>=n*a*a+2
                if sq==n*a*a+2:
                    stats['sharp_plus_two']+=1
                    if sharp is None: sharp=dict(n=n,edges=list(G.edges()),S=[i for i in range(n) if S>>i&1],t=t,sq=sq,counts=h)
            if s%2 and eL==s*(s-1)//2:
                stats['odd_clique_checks']+=1
                assert t<=n-1
    assert stats['sharp_plus_two']>0
    return stats,sharp


def affine(q,X,T=None,mul=None,add=None):
    # T=None means all fibers full; otherwise the x=0 fiber is truncated.
    mul=mul or (lambda a,b:a*b%q); add=add or (lambda a,b:(a+b)%q)
    verts=[(x,y) for x in X for y in (T if x==0 and T is not None else range(q))]
    index={v:i for i,v in enumerate(verts)}; N=len(verts)
    # precompute the unique v satisfying y+v=z, using exact group arithmetic
    solve={(y,z):v for y in range(q) for v in range(q) for z in [add(y,v)]}
    rows=[]
    for x,y in verts:
        r=0
        for u in X:
            w=(u,solve[y,mul(x,u)])
            if w in index:r|=1<<index[w]
        rows.append(r)
    return verts,rows


def check_family(q,k,regular):
    if regular:
        D=q-(2*k+1); d=D; X=list(range(D)); T=None
    else:
        D=q-2*k; d=D-1; X=list(range(D)); T=list(range(1,k*k+1)); assert q>k*k
    assert d>=2
    verts,rows=affine(q,X,T); N=len(verts); g,L=analyze(rows,False)
    assert min(g)==d and max(g)==D and sum(g)%2==0
    assert sum((r>>i)&1 for i,r in enumerate(rows))==d
    full=[x for x in X if T is None or x!=0]
    for x in full:
        S=sum(1<<i for i,(a,b) in enumerate(verts) if a==x)
        assert S.bit_count()==q and q%2
        assert all((r&S).bit_count()==1 for r in rows)
        assert sum(g[i] for i in range(N) if S>>i&1)==N
        assert all((L[i]&S).bit_count()==q-1 for i in range(N) if S>>i&1)
    if regular:
        assert N==d*d+(2*k+1)*d
        assert all(v.bit_count()==N-1-d*(d-1) for v in L)
        # Exact c=k-1/2 check, equivalent to d<=sqrt(n)-c<d+1.
        n=N-d; assert (2*d+2*k-1)**2<=4*n<(2*d+2*k+1)**2
    else: assert N==(d+k)**2+d
    lam=max(z.bit_count() for z in L)
    assert lam<=N-1-d*(d-1)
    return dict(q=q,k=k,regular=regular,N=N,d=d,D=D,degree_counts={str(v):g.count(v) for v in sorted(set(g))},odd_saturated_cells=len(full),forced_odd_diagonal_min=len(full),leave_max=lam,leave_nonisolates=sum(bool(z) for z in L),all_field_rank_lower=(sum(bool(z) for z in L)+lam)//(lam+1),ordinary_rounding_on_cells=N,parity_required_on_cells=N+2)


def gf_mul(a,b,q,poly):
    r=0
    while b:
        if b&1:r^=a
        b>>=1;a<<=1
        if a&q:a^=poly
    return r


def even_controls():
    out=[]
    for q,poly in [(4,0b111),(8,0b1011),(16,0b10011)]:
        for D in sorted({2,q-2,q-1}):
            if D>=q:continue
            verts,rows=affine(q,list(range(1,D+1)),mul=lambda a,b:gf_mul(a,b,q,poly),add=lambda a,b:a^b)
            g,L=analyze(rows,True); N=len(rows); assert g==[D]*N
            for x in range(1,D+1):
                S=sum(1<<i for i,(a,b) in enumerate(verts) if a==x)
                assert S.bit_count()==q and all((r&S).bit_count()==1 for r in rows)
                assert all((L[i]&S).bit_count()==q-1 for i in range(N) if S>>i&1)
            out.append(dict(q=q,D=D,N=N,saturated_even_cells=D))
    return out


if __name__=='__main__':
    stats,sharp=small_audit()
    cases=[check_family(q,k,reg) for k,q in [(1,7),(2,11),(3,17),(4,29),(5,37)] for reg in [True,False]]
    print(json.dumps(dict(small=stats,sharp=sharp,affine_candidates=cases,actual_even_controls=even_controls(),passed=True),sort_keys=True,indent=2))
