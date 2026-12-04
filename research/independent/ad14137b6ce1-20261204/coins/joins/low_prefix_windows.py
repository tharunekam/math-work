"""Capacity of arbitrary integer windows W<=D using the physical center span."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import comb
from finite_bins import dual_bound


@cache
def g(W,k):
    if W<=0 or k<0:return 0
    top=W.bit_length()-1
    return sum(comb(top,i) for i in range(min(k,top)+1))+g(W-(1<<top),k-1)


@cache
def costs(n,m,last):
    # Bins x=jD,...,(j+1)D-1 for x=N-C; W<=D implies lowest j=-1.
    freq=Counter({0:1});unit=1<<n
    for b in range(last//unit+1):
        stop=min(unit,last+1-b*unit)
        for t in range(n):
            offset=(1<<t)-1
            if offset>=stop:break
            K=(stop-1-offset)//(1<<(t+1))+1
            d=b+min(t,1)
            for x in range(m-d+1):
                freq[d+x]+=g(K,x)-g(K,x-1)
        if stop==unit and b+1<=m:freq[b+1]+=1
    return tuple(sorted(freq.items()))


def low_hist(s,m,l,W,base):
    assert 0<W<=1<<l and l<s
    last=int((3-base)*(1<<(s-l)))
    freq=Counter()
    for cost,n in costs(s-l,m,last):
        if n:freq[g(W,m-cost)] +=n
    return freq


def low_price(s,m,l,W,base,bad):
    return dual_bound(low_hist(s,m,l,W,base),bad)


if __name__=='__main__':
    for l in range(1,9):
        for k in range(l+1):
            for w in range(1,(1<<l)+1):
                best=max(sum((((start+i)% (1<<l)).bit_count()<=k) for i in range(w)) for start in range(1<<l))
                assert best==g(w,k)
    for n in range(1,8):
        for last in range(1,3*(1<<n)):
            qcost=lambda j:11 if j<0 else (j>>n)+(j% (1<<n)).bit_count()
            counts=Counter(min(qcost(j),qcost(j+1)) for j in range(-1,last+1))
            expected={k:v for k,v in counts.items() if k<=10}
            assert {k:v for k,v in costs(n,10,last) if v}==expected
    print('All small arcs and truncated adjacent-cost histograms matched enumeration.')
