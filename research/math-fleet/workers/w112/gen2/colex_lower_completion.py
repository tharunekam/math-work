"""Exact clique counts in a colex segment and dense lower-preparation bounds."""
from itertools import combinations
from math import comb
import json


def binomial_expansion(count, degree):
    terms = []
    for i in range(degree, 0, -1):
        if count == 0:
            break
        lo, hi = i-1, i
        while comb(hi, i) <= count:
            hi *= 2
        while hi-lo > 1:
            mid = (lo+hi)//2
            if comb(mid, i) <= count:
                lo = mid
            else:
                hi = mid
        terms.append((lo, i))
        count -= comb(lo, i)
    assert count == 0
    return terms


def clique_counts(r, k):
    terms = binomial_expansion(r, k-1)
    cap = max((a-i for a, i in terms), default=0)
    return [sum(comb(a, i+j) for a, i in terms) for j in range(1, cap+1)]


def acceptable(r,k):
    return all(c <= 4*(k+j)-4 for j, c in enumerate(clique_counts(r,k), 1))


def threshold(k):
    lo,hi=0,1
    while acceptable(hi,k):
        hi*=2
    while hi-lo>1:
        trial=(hi+lo)//2
        if acceptable(trial,k): lo=trial
        else: hi=trial
    return lo


def check_small_segments():
    cases = 0
    for m in range(3,9):
        for p in range(1,m):
            edges=sorted(combinations(range(m),p), key=lambda s:tuple(reversed(s)))
            for r in range(len(edges)+1):
                initial=set(edges[:r]);counts=clique_counts(r,p+1)
                observed=[sum(all(e in initial for e in combinations(t,p)) for t in combinations(range(m),j))
                          for j in range(p+1,m+1)]
                assert observed==counts+[0]*(len(observed)-len(counts))
                cases+=1
    return cases


if __name__=='__main__':
    small=check_small_segments()
    table=[]
    for k in range(3,101):
        r=threshold(k)
        assert r==({3:12,4:24,5:34}.get(k,2*k*k-k-12))
        assert not acceptable(r+1,k) and acceptable(r,k)
        table.append(dict(k=k,top_deficit=r,max_remaining_by_layer=clique_counts(r,k)))
    print(json.dumps(dict(checked_colex_segments=small,thresholds=table),indent=2))
