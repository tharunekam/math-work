from itertools import combinations
from random import Random
from functools import reduce
from operator import xor
import json
rng=Random(1631207)
def plane(x,y): return tuple(sorted((x,y,x^y)))
def template(n): return {plane(x,y):rng.randrange(2) for x in range(1,n) for y in range(x+1,n)}
def col(f,x,y,z): return f[plane(x^y,x^z)]
def compat(S,c): return all(not reduce(xor,(c(*T) for T in combinations(F,3))) for F in combinations(S,4))
def subsets(n):
    return [tuple(i for i in range(n) if mask>>i&1) for mask in range(1,1<<n)]
def span(B):
    U={0}
    for b in B: U|={u^b for u in U}
    return frozenset(U)
def spaces(m,d):
    out={frozenset({0})}
    for j in range(d): out={span((*U,x)) for U in out for x in range(1,1<<m) if x not in U}
    return out
counts=dict(fiber_sets=0,product_maxima=0,constant_rule_maxima=0,polynomial_extensions=0,good_space_counts=0,polynomial_support=0)
for rep in range(18):
    a,m=(2,2) if rep<8 else (1,2)
    n,r=1<<a,1<<m
    f,g=template(n),template(r)
    common=rep%2==0
    h0={x:rng.randrange(2) for x in range(1,n)}
    h={b:h0 if common else {x:rng.randrange(2) for x in range(1,n)} for b in range(1,r)}
    def C(*T):
        T=[(v%n,v//n) for v in T]; Z={z for u,z in T}
        if len(Z)==1:return col(f,*(u for u,z in T))
        if len(Z)==3:return col(g,*(z for u,z in T))
        for z in Z:
            A=[u for u,y in T if y==z]
            if len(A)==2:return h[z^next(y for y in Z if y!=z)][A[0]^A[1]]
        raise AssertionError
    def ok(A,z,S):
        ys=[y for y in S if y!=z]; H=h[z^ys[0]]
        return all(all(h[z^y][u^v]==H[u^v] for y in ys) for u,v in combinations(A,2)) and all(col(f,u,v,w)==(H[u^v]^H[u^w]^H[v^w]) for u,v,w in combinations(A,3))
    fc=lambda *T:col(f,*T); gc=lambda *T:col(g,*T)
    kf=max(len(A) for A in subsets(n) if compat(A,fc))
    kg=max(len(S) for S in subsets(r) if compat(S,gc))
    pred=kf
    for S in subsets(r):
        if len(S)>=2 and compat(S,gc):pred=max(pred,sum(max(len(A) for A in subsets(n) if ok(A,z,S)) for z in S))
    actual=0
    for mask in (range(1,1<<(n*r)) if n*r<=8 or rep<1 else [rng.randrange(1,1<<(n*r)) for _ in range(1500)]):
        T=tuple(i for i in range(n*r) if mask>>i&1); S=tuple(sorted({x//n for x in T})); A={z:tuple(x%n for x in T if x//n==z) for z in S}
        want=compat(A[S[0]],fc) if len(S)==1 else compat(S,gc) and all(ok(A[z],z,S) for z in S)
        got=compat(T,C); assert got==want,(rep,T); counts['fiber_sets']+=1
        if got:actual=max(actual,len(T))
    if n*r<=8 or rep<1:assert actual==pred;counts['product_maxima']+=1
    if common:
        w=max(len(A) for A in subsets(n) if all(col(f,u,v,w)==(h0[u^v]^h0[u^w]^h0[v^w]) for u,v,w in combinations(A,3)))
        assert pred==max(kf,kg*w);counts['constant_rule_maxima']+=1
# Polynomial support and extension counts via explicitly sampled ANFs.
for m in range(2,7):
    for D in range(0,min(3,m)+1):
        mons=[i for i in range(1,1<<m) if i.bit_count()<=D]
        for rep in range(20):
            terms=[0]+[i for i in mons if rng.randrange(2)]
            vals=[reduce(xor,(int(x&i==i) for i in terms),0) for x in range(1<<m)]
            assert vals[0]==1 and sum(vals)>=1<<(m-D);counts['polynomial_support']+=1
            for d in range(1,4):
                if d>m or D*((1<<d)-1)+d>m:continue
                good={frozenset({0})}
                for j in range(d):
                    nxt=set()
                    for U in good:
                        ext=[x for x in range(1<<m) if all(vals[x^u] for u in U)]
                        assert len(ext)>=1<<(m-D*(1<<j));assert len(set(ext)-U)>=1<<(m-D*(1<<j)-1)
                        for x in set(ext)-U:nxt.add(U|{x^u for u in U})
                        counts['polynomial_extensions']+=1
                    good=nxt
                # Gaussian binomial exact; avoid materializing all 3-spaces.
                N=1; denom=1
                for i in range(d):N*=((1<<m)-(1<<i));denom*=((1<<d)-(1<<i))
                assert N%denom==0 and len(good)*(1<<(D*((1<<d)-1)+d))>=N//denom
                counts['good_space_counts']+=1
print(json.dumps(counts,sort_keys=True))
