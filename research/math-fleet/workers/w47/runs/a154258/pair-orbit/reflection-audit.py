"""Audit exact first-coordinate collision classification across every even
divisor of each odd-prime period. Usage: python reflection-audit.py 1500
"""
from math import isqrt
from collections import Counter
import sys
B=int(sys.argv[1])
counts=Counter()
for p in range(3,B+1,2):
    if any(p%d==0 for d in range(3,isqrt(p)+1,2)):
        continue
    a,b=0,1
    v=[]
    states=[]
    while not v or (a,b)!=(0,1):
        v.append(a)
        states.append((a,b))
        a,b=b,(a+b)%p
    T=len(v)
    assert T%2==0
    half=states[T//2]==(0,p-1)
    if half:
        assert T%4==0
    counts['primes']+=1
    counts['half_negation']+=half
    for g in range(2,T+1,2):
        if T%g:
            continue
        for r in range(g):
            predicted=1
            for a in range(r,T,g):
                m=(-a if a%2 else T//2-a)%T
                if (a%2 or half) and m%g==r and m!=a:
                    assert v[a]==v[m]
                    predicted=2
                    break
            actual=max(Counter(v[r::g]).values())
            assert actual==predicted,(p,T,g,r,predicted,actual)
            counts['cosets']+=1
            counts['injective']+=actual==1
print(dict(counts))
