from functools import lru_cache
from math import isqrt, prod
from bisect import bisect_left
from itertools import combinations
from time import monotonic
start=monotonic()
limit=4096
totals=[0]*6
minimum=[None]*6
checked=0
def divisors(m):
    ds=[1]
    p=2
    while p*p<=m:
        if m%p==0:
            power=1; base=ds[:]
            while m%p==0:
                power*=p;m//=p
                ds.extend(x*power for x in base)
        p=3 if p==2 else p+2
    if m>1: ds+=[x*m for x in ds]
    return tuple(sorted(ds))
def all_rows(ds,remain,k,low):
    if k==1:
        if remain>=low:yield (remain,)
        return
    for i in range(bisect_left(ds,low),len(ds)):
        v=ds[i]
        if v**k>=remain:break
        if remain%v:continue
        for tail in all_rows(ds,remain//v,k-1,v+1):
            yield (v,)+tail
def pair(ds,m,n):
    seen=[]
    for row in all_rows(ds,m,n,1):
        r=frozenset(row)
        if any(r.isdisjoint(s) for s in seen):return True
        seen.append(r)
    return False
for m in range(1,limit+1):
    dp=divisors(m)
    ds=divisors(m*m)
    for n in range(2,6):
        square=next(all_rows(ds,m*m,2*n,1),None)
        balanced=pair(dp,m,n)
        assert bool(square)==balanced,(m,n,square,balanced)
        checked+=1
        if balanced:
            totals[n]+=1
            if minimum[n] is None:minimum[n]=m
print('bound',limit,'comparisons',checked,'admissible counts',totals[2:],'first',minimum[2:],'runtime',round(monotonic()-start,2))
