"""Exact same-parity translate cover search after finite cluster compression."""
from functools import lru_cache
from math import isqrt
import json
import sys


def rectangle():
    f=[0,1]
    while len(f)<34:
        f.append(f[-2]+f[-1])
    return {f[i]+f[j]**2:(i,j) for i in range(2,33) for j in range(2,17) if i%3 or j%3}


def solve(points, h, parity, budget):
    full=(1<<h)-1
    by_anchor={}
    for x in points:
        for j in range((x-parity)%2,h,2):
            a=x-j
            by_anchor[a]=by_anchor.get(a,0) | (1<<j)
    owners={}
    for a,m in by_anchor.items():
        if m not in owners or abs(a)<abs(owners[m]):
            owners[m]=a
    masks=[]
    for m in sorted(owners,key=int.bit_count,reverse=True):
        if not any((m & old)==m for old in masks):
            masks.append(m)
    alternatives=tuple(tuple(m for m in masks if m>>j & 1) for j in range(h))
    indices=sorted(range(h),key=lambda i:len(alternatives[i]))
    index_masks=tuple(sum(1<<i for i,m in enumerate(masks) if m>>j&1) for j in range(h))
    def single_mask(uncovered):
        candidates=(1<<len(masks))-1
        bits=uncovered
        while bits and candidates:
            bit=bits & -bits
            candidates &= index_masks[bit.bit_length()-1]
            bits ^= bit
        if candidates:
            return masks[(candidates & -candidates).bit_length()-1]
        return None

    @lru_cache(maxsize=16384)
    def search(uncovered,k):
        if uncovered==0: return ()
        if k==0: return None
        if k==1:
            last=single_mask(uncovered)
            return (last,) if last is not None else None
        gains=sorted(((m&uncovered).bit_count() for m in masks),reverse=True)[:k]
        if sum(gains)<uncovered.bit_count(): return None
        j=next(j for j in indices if uncovered>>j & 1)
        for m in sorted(alternatives[j],key=lambda x:(x&uncovered).bit_count(),reverse=True):
            rec=search(uncovered & ~m,k-1)
            if rec is not None:
                return (m,*rec)
        return None
    found=search(full,budget)
    nodes=search.cache_info().misses
    search.cache_clear()
    return dict(h=h,parity=parity,budget=budget,possible=found is not None,
                anchors=None if found is None else [owners[m] for m in found],
                maximal_masks=len(masks),all_nonzero_masks=len(owners),nodes=nodes)


def maximal(points,budget,parity,lower,upper):
    while upper-lower>1:
        h=(lower+upper)//2
        if solve(points,h,parity,budget)['possible']:
            lower=h
        else:
            upper=h
    return [solve(points,lower,parity,budget),solve(points,upper,parity,budget)]


def prime(x):
    return x>=3 and x%2 and all(x%d for d in range(3,isqrt(x)+1,2))


def prime_example(points,yes,limit=1_000_000):
    anchors=yes['anchors']
    if not anchors:return None
    for n in range(max(5,max(anchors)+3),limit):
        if all(prime(n-a) for a in anchors):
            ps=[n-a for a in anchors]
            witnesses=[]
            for j in range(yes['h']):
                a=next(a for a in anchors if a+j in points)
                s,t=points[a+j]
                witnesses.append([n+j,n-a,s,t])
            return dict(start=n,end=n+yes['h']-1,primes=ps,witnesses=witnesses)
    return None


if __name__=='__main__':
    pts=rectangle(); assert len(pts)==394
    b=int(sys.argv[1]); low={2:10,3:30,4:46,5:55,6:65,7:85}[b]
    for p in (0,1):
        if len(sys.argv)>2:
            boundary=int(sys.argv[2])-p
            yes,no=(solve(pts,h,p,b) for h in (boundary,boundary+1))
        else:
            yes,no=maximal(pts,b,p,low,190)
        assert yes['possible'] and not no['possible']
        print(json.dumps(dict(yes=yes,no=no,prime_witness=prime_example(pts,yes))),flush=True)
