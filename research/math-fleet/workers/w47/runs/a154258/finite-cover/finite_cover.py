"""Lower-bound the number of odd prime divisors in any modular obstruction to A154258."""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from math import isqrt


def prime_factors_table(limit):
    table = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if table[p] == p:
            for x in range(p * p, limit + 1, p):
                if table[x] == x:
                    table[x] = p
    return table


def shifts(limit, parity):
    fibs = [1, 2]  # the distinct positive Fibonacci numbers, starting at F_2
    while fibs[-1] < limit:
        fibs.append(fibs[-1] + fibs[-2])
    return sorted({s + t*t for s in fibs for t in fibs
                   if s + t*t <= limit and (s % 2 or t % 2)
                   and (s + t*t) % 2 != parity})


def verify(limit, parity, budget):
    values = shifts(limit, parity)
    m = len(values)
    # A prime covering two different shifts divides a pair difference.
    spf = prime_factors_table(values[-1] - values[0])
    collisions = set()
    for i, a in enumerate(values):
        for b in values[:i]:
            d = a - b
            while d > 1:
                p = spf[d]
                if p != 2:
                    collisions.add(p)
                while d % p == 0:
                    d //= p
    groups = []
    for p in sorted(collisions):
        masks = {}
        for i, v in enumerate(values):
            r = v % p
            masks[r] = masks.get(r, 0) | (1 << i)
        groups.append((p, sorted((mask for mask in masks.values() if mask.bit_count() > 1),
                                 key=int.bit_count, reverse=True)))
    stats = Counter()

    # Branch instead on distinct primes: after selecting a prime remove ALL its classes.
    def search(active, remaining, available):
        stats['nodes'] += 1
        size = active.bit_count()
        if size <= remaining:
            return True  # singletons can use distinct fresh large primes
        if remaining == 0:
            return False
        need = (size + remaining - 1) // remaining
        caps = []
        choices = []
        for j in available:
            peak = 1
            for mask in groups[j][1]:
                if mask.bit_count() < need and peak >= need:
                    break
                hits = (mask & active).bit_count()
                peak = max(hits, peak)
                if hits >= need:
                    choices.append((j, mask))
            caps.append(peak)
        if sum(sorted(caps + [1]*remaining, reverse=True)[:remaining]) < size:
            stats['capacity_exclusions'] += 1
            return False
        # Every cover uses some class hitting at least ceil(size / remaining).
        for j, mask in choices:
            if search(active & ~mask, remaining-1, available - {j}):
                return True
        return False

    possible = search((1 << m)-1, budget, set(range(len(groups))))
    digest = hashlib.sha256(json.dumps(values,separators=(',', ':')).encode()).hexdigest()
    return dict(max_shift=limit, input_parity=parity, allowed_odd_primes=budget,
                distinct_shifts=m, shifts_sha256=digest, colliding_odd_primes=len(groups),
                cover_exists_for_finite_shifts=possible, **stats)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('limit',type=int)
    p.add_argument('parity',type=int,choices=(0,1))
    p.add_argument('budget',type=int)
    args=p.parse_args()
    print(json.dumps(verify(args.limit,args.parity,args.budget),sort_keys=True))
