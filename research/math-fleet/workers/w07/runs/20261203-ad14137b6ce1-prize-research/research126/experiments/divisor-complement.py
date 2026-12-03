"""Exact support of distinct divisor-complement traces on squarefree M.
Runs four prescribed prime families to dimension ten. No search for favorable outputs.
"""
from itertools import combinations
from functools import lru_cache
from math import gcd, prod
from collections import Counter
import json
from sympy import factorint, isprime

@lru_cache(180000)
def factors(n):
    if n==1:return frozenset()
    if isprime(n):return frozenset([n])
    f=factorint(n)
    assert prod(p**a for p,a in f.items())==n and all(isprime(p) for p in f)
    return frozenset(map(int,f))
def run(tag,seq,d):
    ps=seq[:d];M=prod(ps);allmask=(1<<d)-1
    div=[1]*(1<<d)
    for m in range(1,allmask+1):
        bit=m&-m;div[m]=div[m-bit]*ps[bit.bit_length()-1]
    tr=[x+M//x for x in div[:1<<(d-1)]]
    n=len(tr)
    assert len(set(tr))==n
    sup=set();fullset=set();sums=set();cxs=set()
    for mask in range(1,allmask+1):
        out=fullset if mask==allmask else sup
        sub=mask
        while sub:
            oth=mask^sub
            if sub>oth:
                x,y=div[sub],div[oth]
                assert gcd(x,y)==1
                val=x+y
                out.update(factors(val))
                if mask!=allmask: cxs.add(val)
            sub=(sub-1)&mask
    H=0
    for i in range(n):
        for j in range(i):
            g=div[i&j];x=div[i]//g;y=div[j]//g;h=M//(g*x*y)
            a,b=tr[i],tr[j]
            assert a+b==(g+h)*(x+y) and g+h in cxs and x+y in cxs
            H=max(H,(a+b)//gcd(a,b))
            if d<=7:sums.add(a+b)
    if d<=7:
        assert sup==set().union(*(factors(v) for v in sums))
    sdiv=sup|fullset|set(ps) # all generators do divide a sum p+pq for d>=2
    if d<=6:
        assert sdiv==set().union(*(factors(a+b) for a,b in combinations(div,2)))
    print(json.dumps(dict(family=tag,primes=ps,d=d,M=M,n=n,tracePrimeCount=len(sup),
        ordinaryDivisorPrimeCount=len(sdiv),actualPartialSumValues=len(cxs),
        largestSupportingPrime=max(sup),maxPrimitiveHeight=H)),flush=True)
if __name__=='__main__':
    families={
        'first-primes':(2,3,5,7,11,13,17,19,23,29),
        'first-odd-primes':(3,5,7,11,13,17,19,23,29,31),
        'first-1-mod-4':(5,13,17,29,37,41,53,61,73,89),
        'first-3-mod-4':(3,7,11,19,23,31,43,47,59,67),
    }
    for tag,ps in families.items():
        assert len(set(ps))==len(ps) and all(isprime(p) for p in ps)
        for d in range(3,len(ps)+1):run(tag,ps,d)
