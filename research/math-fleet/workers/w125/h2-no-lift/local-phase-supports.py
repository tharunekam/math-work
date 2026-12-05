"""Exact order-closure and translated-coset pattern classification at the first exceptional prime."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, prod

P = 56598313
SMALL = (7, 11, 13, 23, 31, 127, 487, 599)
SINGLE = ((31,5,1,0),(127,7,1,0),(23,11,1,0),
          (487,27,1,0),(599,23,1,0),(599,13,1,0))
LINKED = ((23,11,11,11),(127,7,7,7),(487,9,3,3))

def prime_factors(n):
    result = []
    d = 2
    while d*d <= n:
        if n%d==0:
            result.append(d)
            while n%d==0:
                n //= d
        d += 1
    if n>1:
        result.append(n)
    return result

@lru_cache(None)
def order(p,k):
    if k==0:
        return 1
    v=p-1
    for f in prime_factors(v):
        while v%f==0 and pow(10,v//f,p)==1:
            v//=f
    for a in range(2,k+1):
        if pow(10,v,p**a)!=1:
            v*=p
    assert pow(10,v,p**k)==1
    return v

def supports():
    for length in range(len(SMALL)+1):
        for subset in combinations(SMALL,length):
            for a in range(4):
                f={p:1 for p in (*subset,P)}
                if a:
                    f[3]=a
                radical_order=lcm(*(order(p,1) for p in f))
                full_order=lcm(*(order(p,2*k) for p,k in f.items()))
                if radical_order==full_order:
                    yield f

def applicable(f, test):
    p,h,t,s=test
    if p not in f or (s and s not in f):
        return False
    rich = order(p,2*f[p])
    if rich%h:
        return False
    outside=lcm(*(order(q,2*k) for q,k in f.items() if q not in {s,p}))
    T=lcm(rich//h,outside)
    if rich//gcd(rich,T)!=h:
        return False
    if s:
        weak=s**(2*f[s])
        delta=pow(10,T,weak)-1
        if (delta*delta)%weak or (delta*t)%weak:
            return False
    return True

def classify(tests):
    excluded=Counter()
    residual=[]
    for f in supports():
        v=prod(p**k for p,k in f.items())
        if v in (P,3*P):
            excluded['previous direct check']+=1
            continue
        label=next((test for test in tests if applicable(f,test)),None)
        if label: excluded[label]+=1
        else: residual.append(v)
    return excluded,sorted(residual)

if __name__=='__main__':
    total=list(supports())
    assert len(total)==252
    a,ten=classify(SINGLE)
    assert len(ten)==10 and ten[0]==50315900257
    print('single local factors:',dict(a))
    print('after six tests:',ten)
    b,residual=classify(SINGLE+LINKED)
    assert not residual and sum(b.values()) == 252
    print('after additionally applying specified linked tests:',dict(b),residual)
