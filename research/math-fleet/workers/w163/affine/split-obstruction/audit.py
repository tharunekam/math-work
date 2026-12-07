import itertools as it, random, json
from functools import lru_cache
from collections import Counter

def rank(xs):
    b={}
    for x in xs:
        while x:
            i=x.bit_length()-1
            if i in b: x^=b[i]
            else: b[i]=x;break
    return len(b)

def plane(x,y,z):
    return tuple(sorted((x^y,x^z,y^z)))

@lru_cache(None)
def geom(m):
    ps=sorted({tuple(sorted((u,v,u^v))) for u in range(1,1<<m) for v in range(u+1,1<<m)})
    return {p:1<<i for i,p in enumerate(ps)}, {1<<i:sum(1<<u for u in p) for i,p in enumerate(ps)}

@lru_cache(None)
def shape(m,A):
    idx,dr=geom(m)
    P=frozenset(idx[plane(*t)] for t in it.combinations(A,3))
    W=tuple({sum_mask(idx[plane(*t)] for t in it.combinations(q,3)) for q in it.combinations(A,4)})
    return P,W,tuple(dr[p] for p in P)

def sum_mask(xs):
    r=0
    for x in xs:r^=x
    return r

def check(m,B,C):
    b,wB,dB=shape(m,B);c,wC,dC=shape(m,C)
    A=tuple(B)+tuple(x+(1<<m) for x in C)
    p,w,d=shape(m+1,A)
    S={x^y for x in B for y in C}
    edges={tuple(sorted((x^z,y^z))) for X,Y in [(B,C),(C,B)] for x,y in it.combinations(X,2) for z in Y}
    e,n=len(edges),len(S)
    rw,rd=rank(w),rank(d); rwi,rdi=rank(wB+wC),rank(dB+dC)
    assert len(p)==len(b|c)+e
    assert rw==rwi+e-n+1,(m,B,C,rw,rwi,e,n)
    assert rd==rdi+n-1,(m,B,C,rd,rdi,n)
    delta=len(p)-rw-rd
    assert delta==len(b|c)-rwi-rdi
    db=len(b)-rank(wB)-rank(dB); dc=len(c)-rank(wC)-rank(dC)
    interW=rank(wB)+rank(wC)-rwi; interD=rank(dB)+rank(dC)-rdi
    assert delta==db+dc-len(b&c)+interW+interD
    cnt['splits']+=1;cnt['nonzero']+=delta>0
    if not db and not dc:
        rI=rank(geom(m)[1][p] for p in b&c)
        assert delta==interD-rI
        common={x^y for x,y in it.combinations(B,2)} & {x^y for x,y in it.combinations(C,2)}
        assert delta<=len(common)-rank(common)-rI
        cnt['saturated_sides']+=1;cnt['saturated_nonzero']+=delta>0
        if delta and (not examples or len(B)+len(C)<examples[0][0]):
            examples[:]=[(len(B)+len(C),m,B,C,delta,interD,rI,len(common))]
    return delta

cnt=Counter(); examples=[]
for m in range(1,3):
    subsets=[tuple(x for x in range(1<<m) if mask>>x&1) for mask in range(1,1<<(1<<m))]
    for B in subsets:
        for C in subsets:check(m,B,C)
    shape.cache_clear()
rng=random.Random(16312)
for m,trials in [(3,1200),(4,800),(5,300)]:
    for _ in range(trials):
        B=tuple(sorted(rng.sample(range(1<<m),rng.randint(1,min(13,1<<m)))))
        C=tuple(sorted(rng.sample(range(1<<m),rng.randint(1,min(13,1<<m)))))
        check(m,B,C)
    shape.cache_clear()
print(json.dumps({'counts':cnt,'smallest_observed_example':examples},sort_keys=True))
