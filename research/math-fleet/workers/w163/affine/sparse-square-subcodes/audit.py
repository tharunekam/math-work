#!/usr/bin/env python3
"""Exact F2 diagnostics for W163 sparse square orbits and low-rank subcodes."""
from itertools import combinations
import json, random

rng = random.Random(1612901)
C = dict(families=0, positive_mean=0, noncommuting=0, pair_checks=0,
         compression_rank_pairs=0, rectangular_rank_pairs=0, square_linearity=0,
         nilpotent_rank_bounds=0, nilpotent_spaces=0, evaluation_profiles=0,
         common_image_checks=0, scalar_subcodes=0, high_rank_code_witnesses=0,
         code_orbit_witnesses=0, code_nilpotent_witnesses=0, tilted_cases=0,
         nonzero_window=0, nonzero_common_image=0, nontrivial_subcode=0,
         restricted_nilpotent_spaces=0, hybrid_checks=0)

def dot(u,v): return (u&v).bit_count()&1

def units(n): return [1<<i for i in range(n)]

def add(A,B): return [a^b for a,b in zip(A,B)]

def lin(b,v):
    r=0
    while v:
        k=(v&-v).bit_length()-1; r^=b[k]; v&=v-1
    return r

def mv(A,v): return sum(dot(a,v)<<i for i,a in enumerate(A))

def tr(A,n): return [mv(A,v) for v in units(n)]

def mul(A,B): return [lin(B,a) for a in A]

def sq(A): return mul(A,A)

def comm(A,B): return add(mul(A,B),mul(B,A))

def basis(xs):
    p={}
    for v in xs:
        while v:
            k=v.bit_length()-1
            if k in p: v^=p[k]
            else: p[k]=v; break
    return list(p.values())

def rank(A): return len(basis(A))

def ker(A,n):
    rows=list(A); piv=[]; j=0
    for i in range(n):
        k=next((k for k in range(j,len(rows)) if (rows[k]>>i)&1),None)
        if k is None: continue
        rows[j],rows[k]=rows[k],rows[j]
        for k in range(len(rows)):
            if k!=j and (rows[k]>>i)&1: rows[k]^=rows[j]
        piv.append(i); j+=1
    return [v ^ sum(dot(rows[j],v)<<i for j,i in enumerate(piv))
            for i,v in enumerate(units(n)) if i not in piv]

def span(b): return [lin(b,v) for v in range(1<<len(b))]

def restrict(A,rows,cols):
    colsA=[mv(A,c) for c in cols]
    return [sum(dot(r,c)<<j for j,c in enumerate(colsA)) for r in rows]

def is_alt(A): return all(not dot(a,1<<i) for i,a in enumerate(A)) and A==tr(A,len(A))

def fam(P,es):
    fs=[P]
    for e in es: fs += [add(a,e) for a in fs]
    return fs

def op(n):
    A=[0]*n
    for i,j in combinations(range(n),2):
        if rng.getrandbits(1): A[i]^=1<<j; A[j]^=1<<i
    return [A[i^1] for i in range(n)]

def rank2(n):
    u,v=rng.randrange(1<<n),rng.randrange(1<<n)
    A=[(v if dot(u,e) else 0)^(u if dot(v,e) else 0) for e in units(n)]
    return [A[i^1] for i in range(n)]

def M(n): return [1<<(i^1) for i in range(n)]

def sp(u,v,n): return dot(mv(M(n),u),v)

def alt_compress(fs,n):
    """Affine alternating forms; return a simultaneous zero restriction."""
    N=len(fs); init=sum(map(rank,fs)); b=units(n)
    assert all(is_alt(f) for f in fs)
    while True:
        rs=[restrict(f,b,b) for f in fs]
        h=next((i for i in range(1,N) if rs[i]!=rs[0]),None)
        if h is None:
            b=[lin(b,w) for w in ker(rs[0],len(b))]
            break
        D=add(rs[0],rs[h]); r=rank(D); k=ker(D,len(b));
        for i,a in enumerate(rs):
            assert add(a,rs[i^h])==D
            assert rank(a)+rank(rs[i^h])>=2*rank(restrict(a,k,k))+r
            C['compression_rank_pairs']+=1
        b=[lin(b,w) for w in k]
    assert (n-len(b))*N<=2*init
    assert all(not any(restrict(f,b,b)) for f in fs)
    return b

def rect_compress_linear(gens,n,m,full):
    """Linear family of n by m matrices; balanced row/column restriction."""
    left,right=units(n),units(m)
    if full:
        fs=fam([0]*n,gens)
        mean_num=sum(map(rank,fs)); N=len(fs)
    while True:
        rs=[restrict(f,left,right) for f in gens]
        D=next((a for a in rs if any(a)),None)
        if D is None: break
        r=rank(D); l=ker(tr(D,len(right)),len(left)); k=ker(D,len(right))
        assert len(l)==len(left)-r and len(k)==len(right)-r
        if full:
            for f in fs:
                a=restrict(f,left,right)
                assert rank(a)+rank(add(a,D))>=2*rank(restrict(a,l,k))+r
                C['rectangular_rank_pairs']+=1
        left=[lin(left,w) for w in l]; right=[lin(right,w) for w in k]
    q=n-len(left); assert q==m-len(right)
    if full: assert q*N<=2*mean_num
    J=ker(left,n)
    assert len(J)==q
    assert all(not any(restrict(f,left,right)) for f in gens)
    return right,J,q

def image(A,b): return basis(mv(A,v) for v in b)

def assert_iso(forms,b):
    assert all(not any(restrict(f,b,b)) for f in forms)

def nilpotent_space(E,fs,ds,n,h,domain=None):
    N=len(fs); mus=sum(map(rank,ds)); e2=sq(E)
    D=units(n) if domain is None else domain
    K=[lin(D,w) for w in ker(tr([mv(e2,v) for v in D],n),len(D))]
    forms=[mul(M(n),mul(E,mul(A,E))) for A in fs]
    rs=[restrict(f,K,K) for f in forms]
    for x,(A,R) in enumerate(zip(fs,ds)):
        der=add(R,ds[x^h]); assert comm(A,E)==add(add(e2,E),der)
        assert rs[x]==restrict(mul(M(n),mul(E,der)),K,K)
        assert rs[x]==restrict(mul(M(n),mul(der,E)),K,K)
        # exact operator identity: E A E = E^2 A + E^3 + E^2 + E R.
        assert mul(E,mul(A,E))==add(add(mul(e2,A),mul(e2,E)),add(e2,mul(E,der)))
        assert rank(rs[x])<=rank(der)
        C['nilpotent_rank_bounds']+=1
    B=alt_compress(rs,len(K)); L=[lin(K,w) for w in B]; Z=image(E,L)
    assert len(image(E,K))==len(image(E,D))-len(image(e2,D))
    assert (len(image(E,D))-len(image(e2,D))-len(Z))*N<=4*mus
    assert_iso([M(n)]+[mul(M(n),A) for A in fs],Z)
    C['nilpotent_spaces']+=1
    if domain is not None: C['restricted_nilpotent_spaces']+=1
    return Z

def process(P,es,n,full=True,try_code=True):
    s=len(es); fs=fam(P,es); N=len(fs); ds=[add(sq(A),A) for A in fs]; mus=sum(map(rank,ds));
    forms=[M(n)]+[mul(M(n),A) for A in fs]; assert all(is_alt(f) for f in forms)
    C['families']+=1; C['positive_mean']+=bool(mus); C['noncommuting']+=any(any(comm(a,b)) for a,b in combinations(es,2))
    us=[]; ts=[sq(e) for e in es]; normals=[]
    for i,e in enumerate(es):
        rs=[mul(M(n),add(d,ds[x^(1<<i)])) for x,d in enumerate(ds)]
        assert sum(map(rank,rs))<=2*mus
        u=alt_compress(rs,n); us.append(ker(u,n))
        normals += mul(us[-1],e)
    for i,j in combinations(range(s),2):
        e,f=es[i],es[j]; D=comm(e,f)
        assert rank(D)*N<=4*mus
        normals+=D+mul(D,e)+mul(D,f)
        normals+=mul(us[i],ts[j])+mul(us[j],e)+mul(us[j],mul(e,f))
    W=ker(normals,n); c=n-len(W); assert c*N<= (4*s+24*(s*(s-1)//2))*mus
    C['nonzero_window']+=bool(W)
    # Every diagonal pairing is a quadratic Boolean polynomial; basis vectors
    # and pair sums suffice to check the entire W, including large examples.
    for v in W+[a^b for a,b in combinations(W,2)]:
        orbit=[mv(t,v) for t in ts]
        for a,b in combinations(orbit,2):
            assert all(dot(a,mv(F,b))==0 for F in forms)
            C['pair_checks']+=len(forms)
    for h in range(N):
        E=fs[h]; E=add(E,P); E2=sq(E); T=lin_matrix(ts,h,n)
        assert all(mv(E2,v)==mv(T,v) for v in W)
        C['square_linearity']+=len(W)
    gens=[tr([mv(t,v) for t in ts],n) for v in W]
    # Matrix L_v: F2^s -> F2^n, whose columns are E_i^2 v.
    assert all(len(a)==n for a in gens)
    H0,J,q=rect_compress_linear(gens,n,s,full and len(W)<=12)
    C['nonzero_common_image']+=bool(J); C['nontrivial_subcode']+=bool(H0)
    if full and len(W)<=12:
        profiles=[rank(tr([mv(t,v) for t in ts],n)) for v in span(W)]
        C['evaluation_profiles']+=len(profiles); assert q<=2*max(profiles,default=0)
    for h in H0:
        # Check on scalar basis, and later for every scalar combination.
        assert all(rank(J+[mv(lin_matrix(ts,h,n),v)])==len(J) for v in W)
    for h in span(H0):
        E=add(fs[h],P); E2=sq(E)
        for v in W:
            assert rank(J+[mv(E2,v)])==len(J)
            C['common_image_checks']+=1
        assert rank(E2)<=c+q
    C['scalar_subcodes']+=1
    # Apply the restricted nilpotent inequality to the SAME W, then compress
    # all scalar-subcode forms simultaneously on W. Here t is an observed
    # common-isotropic lower bound, not an assertion of maximality.
    Hvec=span(H0)
    if len(Hvec)<=16:
        Es=[add(fs[h],P) for h in Hvec]
        t=max((len(nilpotent_space(E,fs,ds,n,h,W)) for E,h in zip(Es,Hvec)),default=0)
        assert all((len(image(E,W))-q-t)*N<=4*mus for E in Es)
        rs=[restrict(mul(M(n),E),W,W) for E in Es]
        B=alt_compress(rs,len(W)); Z=[lin(W,v) for v in B]
        assert (len(W)-len(Z))*N<=2*((q+t)*N+4*mus)
        assert_iso([mul(M(n),E) for E in Es],Z)
        C['hybrid_checks']+=1
    hlist=list(range(1,N)) if n<=12 else [1<<i for i in range(s)]
    for h in hlist: nilpotent_space(add(fs[h],P),fs,ds,n,h)
    if try_code and s>=3:
        d=(s+1)//2
        minrank=min(rank(add(P,fs[h])) for h in range(1,N))
        if (minrank-3*(d-1))*N > (4*s+24*(s*(s-1)//2)+4)*mus:
            C['high_rank_code_witnesses']+=1
            probes=W+[a^b for a,b in combinations(W,2)]+[lin(W,(1<<len(W))-1)]
            if full and len(W)<=12: probes=span(W)
            Z=next((b for v in probes if len(b:=basis(mv(t,v) for t in ts))>=d),None)
            if Z is not None:
                assert_iso(forms,Z); C['code_orbit_witnesses']+=1
            else:
                # In the exact nilpotent examples all orbit ranks are zero.
                # Only use the constructive second alternative when q<=2(d-1).
                assert q<=2*(d-1) and H0
                h=H0[0]; E=add(fs[h],P); Z=nilpotent_space(E,fs,ds,n,h)
                assert len(Z)>=d; C['code_nilpotent_witnesses']+=1

def lin_matrix(es,h,n):
    r=[0]*n
    for i,e in enumerate(es):
        if h>>i&1: r=add(r,e)
    return r

def dbl(A):
    """Hyperbolic double of A, interleaving primal and dual coordinates."""
    k=len(A); B=tr(A,k); out=[0]*(2*k)
    for i in range(k):
        out[2*i]=sum(1<<(2*j) for j in range(k) if A[i]>>j&1)
        out[2*i+1]=sum(1<<(2*j+1) for j in range(k) if B[i]>>j&1)
    return out

for _ in range(100):
    n=2*rng.randint(2,5); s=rng.randint(1,4)
    process(op(n),[op(n) for _ in range(s)],n)
for _ in range(160):
    n=2*rng.randint(3,6); s=rng.randint(1,4); chars=[rng.randrange(1<<s) for _ in range(n//2)]
    es=[[e if chars[i//2]>>j&1 else 0 for i,e in enumerate(units(n))] for j in range(s)]
    P=es[0].copy()
    if _%3==0: P=add(P,rank2(n))
    if _%4==0: es[-1]=add(es[-1],rank2(n))
    process(P,es,n)
# Exact commuting selectors: high rank and a large common orbit.
for s in range(3,6):
    n=2*(1<<s); es=[[e if (i//2)>>j&1 else 0 for i,e in enumerate(units(n))] for j in range(s)]
    process([0]*n,es,n,full=False)
# Exact square-zero tilted directions: every E^2 is zero, but rank E is large.
# Multiplication by field elements on a binary 4-space, then upper off-diagonal.
def gf16mul(a,b):
    x=0
    for i in range(4):
        if b>>i&1:x^=a<<i
    for i in range(6,3,-1):
        if x>>i&1:x^=0b10011<<(i-4)
    return x
for s in (3,4):
    k=8; P=[(1<<i) if i<4 else 0 for i in range(k)]
    es=[]
    for j in range(s):
        A=tr([gf16mul(1<<j,v) for v in units(4)],4)
        es.append([a<<4 for a in A]+[0]*4)
    process(dbl(P),[dbl(e) for e in es],16,full=False)
    C['tilted_cases']+=1
print(json.dumps(C,sort_keys=True))
