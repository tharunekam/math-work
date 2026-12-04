#!/usr/bin/env python3
"""Directly certify two strict records using an integer-square-root bound and exact trial division."""
import json
import math


def small_primes(bound):
    primes = []
    for k in range(2, bound+1):
        if all(k % p for p in primes if p*p <= k):
            primes.append(k)
    return primes


def factor(x, primes):
    rest = x
    powers = {}
    for p in primes:
        if p*p > rest:
            break
        while rest % p == 0:
            powers[p] = powers.get(p, 0) + 1
            rest //= p
    if rest > 1:
        powers[rest] = 1
    assert math.prod(p**v for p,v in powers.items()) == x
    return powers


def example(n,r):
    primes = small_primes(math.isqrt(n))
    def details(x):
        powers = factor(x,primes)
        tau = math.prod(v+1 for v in powers.values())
        return dict(m=x, factors=powers, tau=tau, score=x+tau)
    index = details(r)
    # For every m strictly below 'start', m+tau(m) <= m+2*isqrt(n) < r.
    start = r - 2*math.isqrt(n)
    before = max((details(m) for m in range(start,r)),key=lambda x:x['score'])
    after = [details(m) for m in range(r+1,n)]
    first = next(x for x in after if x['score']>index['score'])
    best = max(after,key=lambda x:x['score'])
    assert n%360360==0 and before['score']<index['score']==n+2<first['score']
    return dict(n=n, r=r,trial_division_first_index=start, earlier_upper_bound=r-1,
                prior_max=before, equality_record=index, first_later_strict_record=first,
                maximum_later_predecessor=best)


if __name__=='__main__':
    print(json.dumps([example(14414400,14414370),example(473152680,473152592)],indent=2))
