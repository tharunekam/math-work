"""Exact Taylor coefficients of a multivariate queue transform and its log."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb


@lru_cache(None)
def compositions(total, n):
    if n == 1:
        return [(total,)]
    return [(j,) + tail for j in range(total+1) for tail in compositions(total-j,n-1)]


def prepare(k, degree):
    powers = [p for n in range(degree+1) for p in compositions(n,k)]
    rank = {p: index for index, p in enumerate(powers)}
    parents = []
    convolutions = []
    for p in powers:
        parents.append([(j,rank[p[:j]+(a-1,)+p[j+1:]]) for j,a in enumerate(p) if a])
        lower = []
        for split in product(*(range(a+1) for a in p)):
            d = sum(split)
            if d and d < sum(p):
                rem = tuple(a-b for a,b in zip(p,split))
                lower.append((d,rank[split],rank[rem]))
        convolutions.append(lower)
    return powers, parents, convolutions


def check(m, k, shape):
    powers, parents, convolutions = shape
    size = len(powers)
    unit = [Q(1)]+[Q(0)]*(size-1)
    nxt = [unit]*(k+2)
    for i in range(k,0,-1):
        horizon = m-i
        layer = []
        for j in range(i+1):
            rate = horizon+j
            if rate == 0:
                layer.append(unit)
                continue
            coefficients=[]
            for h in range(size):
                val = horizon*nxt[j+1][h]
                if j:
                    val += j*layer[j-1][h]
                    val += j*sum(coefficients[z] for index,z in parents[h] if index>=i-1)
                coefficients.append(val/rate)
            layer.append(coefficients)
        nxt=layer
    f=nxt[1]
    weighted_log=[Q(0)]
    for h in range(1,size):
        total = sum(powers[h])*f[h]
        total -= sum(weighted_log[l]*f[r] for _,l,r in convolutions[h])
        weighted_log.append(total)
        if total <= 0:
            raise AssertionError((m,k,powers[h],total))
    return size-1


if __name__ == '__main__':
    total = 0
    for k,degree,last_m in [(2,20,10),(3,12,10),(4,9,10),(5,7,9),(6,6,8)]:
        shape=prepare(k,degree)
        row=sum(check(m,k,shape) for m in range(k,last_m+1))
        assert row == (last_m-k+1)*(comb(k+degree,degree)-1)
        print(f"k={k}, m={k}..{last_m}, orders 1..{degree}: {row} positive coefficients",flush=True)
        total+=row
    print(f"Total: {total} strictly positive exact coefficients",flush=True)
