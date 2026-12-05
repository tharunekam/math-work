"""Replay integer-field certificates with carryless multiplication and no log tables."""
import csv,math,sys,runpy
from pathlib import Path
from functools import cache
from collections import Counter
ROOT=Path(__file__).resolve().parent
V=runpy.run_path(str(ROOT/'verify-rational-simple.py'))
@cache
def primes(n):
    result=[];j=2
    while j*j<=n:
        if n%j==0:
            result.append(j)
            while n%j==0:n//=j
        j+=1
    if n>1:result.append(n)
    return result
def verify(r):
    d,o,m,f,y,*xs=map(int,r)
    assert pow(2,o,d)==1 and all(pow(2,o//p,d)!=1 for p in primes(o)) and 2%math.gcd(o,m)==0
    assert V['field'](m,f)
    allxs=[z for x in xs for z in (x,x^1)]
    assert len(set(allxs))==6 and all(0<=x<1<<m for x in allxs)
    for x in xs:
        assert V['pow2'](x,d,f)^V['pow2'](x^1,d,f)==y
        assert V['pow2'](x,d-1,f)!=V['pow2'](x^1,d-1,f)
    return d,m
if __name__=='__main__':
    bound=int(sys.argv[2])
    with open(sys.argv[1]) as f:
        table=csv.reader(f);next(table);data=[verify(r) for r in table]
    possible={d for d in range(5,bound+1,2) if d%3};positive=set()
    for k in range(2,bound.bit_length()+1,2):
        for d in [(1<<k)+1,(1<<(2*k))-(1<<k)+1]:
            if d<=bound:positive.add(d)
    seen={d for d,m in data};assert len(seen)==len(data) and seen==possible-positive
    print('All',len(data),'ordinary, simple six-input certificates independently verified.')
    print('Remaining Gold and Kasami odd cores:',sorted(positive))
    print('Witness field dimensions:',dict(sorted(Counter(m for d,m in data).items())))
