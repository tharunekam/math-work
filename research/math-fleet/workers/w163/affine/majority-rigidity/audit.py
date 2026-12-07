#!/usr/bin/env python3
"""Exact GF(2) and integer audit for majority-rigidity note; not a Lean checker."""
from itertools import combinations
from math import comb
from collections import Counter, defaultdict
from random import Random
from fractions import Fraction
from functools import reduce
from operator import xor

R=Random(16320261207)
counts=Counter()

def xorall(xs): return reduce(xor,xs,0)
def span(vs):
    S={0}
    for v in vs: S |= {x^v for x in S}
    return frozenset(S)
def basis(vs):
    B={}
    for v in vs:
        while v:
            i=v.bit_length()-1
            if i not in B: B[i]=v; break
            v ^= B[i]
    # Canonical reduced echelon basis, independent of insertion order.
    for i in sorted(B):
        for j in B:
            if j>i and ((B[j]>>i)&1): B[j]^=B[i]
    return tuple(B[i] for i in sorted(B))

def geom(m):
    N=1<<m
    P=sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,N),2)})
    pid={p:i for i,p in enumerate(P)}
    tri={T:1<<pid[tuple(sorted((T[0]^T[1],T[0]^T[2],T[1]^T[2])))] for T in combinations(range(N),3)}
    tet={T:xorall(tri[X] for X in combinations(T,3)) for T in combinations(range(N),4)}
    U=sorted({tuple(sorted(span(B))) for B in combinations(range(1,N),3) if B[0]^B[1]!=B[2]})
    rows={}
    cosets={}
    for u in U:
        u_set=set(u)
        in_planes=[(p,i) for p,i in pid.items() if set(p)<=u_set]
        rows[u]={w:sum(1<<i for p,i in in_planes if w and w not in p) for w in u}
        remaining=set(range(N)); cs=[]
        while remaining:
            x=min(remaining); C=tuple(sorted(x^v for v in u));cs.append(C);remaining.difference_update(C)
        cosets[u]=cs
    assert len(P)==(N-1)*(N-2)//6
    assert len(basis(tet.values()))==len(P)-(N-1-m)
    for T,r in tet.items():
        u=tuple(sorted(span(T[0]^v for v in T[1:])))
        if len(u)==4: assert r==0 and xorall(T)==0
        else: assert len(u)==8 and r==rows[u][xorall(T)]
        counts['tetrahedron_local_row']+=1
    for u,rr in rows.items():
        assert len(basis(rr.values()))==3
        for x in u:
            for y in u:
                assert rr[x]^rr[y]==rr[x^y]
                counts['local_linearity']+=1
        hist=Counter(xorall(T) for T in combinations(u,4))
        assert hist[0]==14 and all(hist[w]==8 for w in u if w)
        counts['local_sum_multiplicities']+=1
    return N,P,tri,tet,U,rows,cosets

def phi(x):
    vals=[0,0,0,0,0,2,6,16,32]
    x=Fraction(x); i=int(x)
    return vals[8] if i==8 else vals[i]+(x-i)*(vals[i+1]-vals[i])

# Exhaust every subset and every linear functional in a single 3-coset.
N,P,tri,tet,U,rows,cosets=geom(3)
mins={j:100 for j in range(9)}
for mask in range(1<<8):
    A=[x for x in range(8) if (mask>>x)&1]
    ts=list(combinations(A,4))
    for l in range(1,8):
        a=sum((l&x).bit_count()%2==0 for x in A); b=len(A)-a
        direct=sum((l&xorall(T)).bit_count()%2 for T in ts)
        assert direct==a*comb(b,3)+b*comb(a,3)
        assert direct>=phi(len(A))
        mins[len(A)]=min(mins[len(A)],direct)
        counts['local_occupancy']+=1
    if len(A)>=5:
        assert basis(tet[T] for T in ts)==basis(tet.values())
        counts['local_majority_rank']+=1
assert [mins[j] for j in range(9)]==[phi(j) for j in range(9)]

# Exhaust the balanced two-coset boundary, in F2^4 for a fixed 3-space.
N,P,tri,tet,U,rows,cosets=geom(4)
u=tuple(range(8)); rr=rows[u]
for X in combinations(range(8),4):
    for Y in combinations(range(8,16),4):
        A=set(X+Y)
        w1,w2=xorall(X),xorall(Y)
        local=basis([tet[X],tet[Y]])
        assert local==basis([rr[w1],rr[w2]])
        annihilators=[]
        for l in range(1,8):
            P0=[x for x in range(8) if (l&x).bit_count()%2==0]
            evens=all(sum((x^v) in A for v in P0)%2==0 for x in range(16))
            orth=((l&w1).bit_count()%2==0 and (l&w2).bit_count()%2==0)
            assert evens==orth
            if orth: annihilators.append(l)
            counts['balanced_derivative']+=1
        assert 1+len(annihilators)==2**(3-len(local))
        counts['balanced_rank']+=1

# Exhaust all half and strict-majority sets containing 0 in F2^4.
# Translation preserves row space and plane coverage, so all cases are covered.
full=basis(tet.values()); plane_full=set(tri.values())
for k in range(8,17):
    for tail in combinations(range(1,16),k-1):
        A=(0,)+tail
        wa=basis(tet[T] for T in combinations(A,4))
        pa={tri[T] for T in combinations(A,3)}
        if k>8:
            assert wa==full and pa==plane_full
            counts['global_strict_majority']+=1
        else:
            nondegenerate=all(any(sum((x^v) in A for v in (0,*p))%2 for x in range(16)) for p in P)
            if nondegenerate:
                assert wa==full and pa==plane_full
                counts['global_nondegenerate_half']+=1
            counts['global_half_tested']+=1

# Verify the robust inequality via direct tetrahedron counts versus local decomposition.
for m,reps in [(3,250),(4,250),(5,100)]:
    N,P,tri,tet,U,rows,cosets=geom(m)
    ts=list(tet.items())
    for _ in range(reps):
        A=set(R.sample(range(N),R.randrange(N+1))); g=R.getrandbits(len(P))
        direct_full=sum((g&r).bit_count()%2 for T,r in ts)
        direct_A=sum((g&r).bit_count()%2 for T,r in ts if all(x in A for x in T))
        local_full=local_A=0
        for u in U:
            rr=rows[u]
            ones={w for w in u if (g&rr[w]).bit_count()%2}
            if not ones: continue
            assert len(ones)==4
            local_full+=32*len(cosets[u])
            for C in cosets[u]:
                anchor=C[0]
                a=sum(x in A and (x^anchor) not in ones for x in C)
                b=sum(x in A and (x^anchor) in ones for x in C)
                local_A+=a*comb(b,3)+b*comb(a,3)
                counts['robust_coset']+=1
        assert direct_full==local_full and direct_A==local_A
        assert 32*direct_A>=phi(Fraction(8*len(A),N))*direct_full
        counts['robust_global']+=1
    # sharp half-density spanning counterexample, with low 3 bits the quotient.
    A=[x for x in range(N) if x%8 in (0,1,2,4)]
    missing=(1,6,7)
    base_tri={tuple(sorted((a^b,a^c,b^c))) for a,b,c in combinations((0,1,2,4),3)}
    assert missing not in base_tri and len(A)*2==N and len(span(A))==N
    g=sum(1<<i for i,p in enumerate(P) if tuple(sorted(x%8 for x in p))==missing)
    assert all((g&tri[T]).bit_count()%2==0 for T in combinations(A,3))
    assert any((g&r).bit_count()%2 for r in tet.values())
    counts['sharp_half_examples']+=1

# Exact arithmetic cancellation in the near-monochromatic estimate.
for m in range(3,12):
    N=1<<m; T=N*(N-1)*(N-2)*(N-4)//24
    for n in range(N//2+1,N+1):
        p=phi(Fraction(8*n,N)); assert p>0
        a=4*(m-1)*Fraction(128*comb(n,4),T)*Fraction(comb(N,3),comb(n,3))/p
        b=Fraction(512*(m-1)*(n-3),N-4)/p
        assert a==b
        counts['repair_constant']+=1
print('PASS exact independent GF(2) / integer audit')
for k,v in sorted(counts.items()): print(k,v)
