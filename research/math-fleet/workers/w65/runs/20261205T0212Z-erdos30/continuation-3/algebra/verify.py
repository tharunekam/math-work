"""Replay the mixed-chart constructions, overlap distribution and binary switch systems."""
from collections import Counter
from itertools import combinations
import json
from math import comb, gcd, isqrt

SAMPLES = [
    (7, [0, 1, 4, 10, 18, 23, 25], [(5, 14), (17, 31)]),
    (11, [0, 1, 4, 13, 28, 33, 47, 54, 64, 70, 72], [(1, 99), (31, 95), (41, 44)]),
    (13, [0, 2, 5, 25, 37, 43, 59, 70, 85, 89, 98, 99, 106],
     [(1, 32), (11, 124), (89, 18)]),
]

def odd_primes(n):
    return [p for p in range(3, n + 1, 2) if all(p % d for d in range(2, isqrt(p) + 1))]

def nonsquare(p):
    return next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)

def bose(p):
    """First primitive a+bθ, trying a=0,...,p-1 and then b=1,...,p-1."""
    delta, period = nonsquare(p), p * p - 1
    for a in range(p):
        for b in range(1, p):
            x, y, marks = 1, 0, []
            for j in range(period):
                if y == 1:
                    marks.append(j)
                x, y = (a*x + b*y*delta) % p, (b*x + a*y) % p
                if (x, y) == (1, 0):
                    break
            if j == period - 1:
                assert len(marks) == p
                diff = {(x-y) % period for x in marks for y in marks if x != y}
                assert diff == {d for d in range(period) if d % (p+1) != 0}
                return period, (a, b), marks
    raise AssertionError('No primitive element')

def check_overlaps(p):
    period, _, D = bose(p)
    u = 1 + period//2
    assert gcd(u, period) == 1
    twisted = [(u*x) % period for x in D]
    corr = Counter((a-b) % period for a in D for b in twisted)
    assert (corr[0], corr[period//2]) == ((p-1)//2, (p+1)//2)
    freq = Counter(corr[t] for t in range(period) if t not in (0, period//2))
    expected = {0:(p*p+4*p-13)//4, 1:(p-1)**2//2, 2:(p*p-1)//4}
    assert freq == expected
    return expected

def switch_nullity(p):
    delta, pivots = nonsquare(p), {}
    for a, b in combinations(range(p), 2):
        c = (a*a + a*b - 2*delta) * pow(b-a, -1, p) % p
        d = (-a-b-c) % p
        row = (1<<a) ^ (1<<b) ^ (1<<c) ^ (1<<d)
        while row:
            pivot = row.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return p - len(pivots)

def orbit(period, S):
    return min(tuple(sorted((sign*(a-b)) % period for a in S))
               for b in S for sign in (1, -1))

def chart_sample(p, R, placement):
    period, generator, D = bose(p)
    sets, orbit_options, units = {}, {}, {}
    for u in range(1, period):
        if gcd(u, period) != 1:
            continue
        S = {u*a % period for a in D}
        key = orbit(period, S)
        units[u] = key
        options = orbit_options.setdefault(key, set())
        for t in range(period):
            mask = sum(1<<i for i, r in enumerate(R) if (r-t) % period in S)
            options.add(mask)
            if (u,t) in placement:
                sets[(u,t)] = [r for i, r in enumerate(R) if mask & (1<<i)]
    assert len(set(units[u] for u,t in placement)) == len(placement)
    assert set().union(*(set(s) for s in sets.values())) == set(R)
    assert len({b-a for a, b in combinations(R, 2)}) == len(R)*(len(R)-1)//2
    # The largest gap can be cut, and every full-chart lift must fit all residues.
    single = min(period - max((key[(i+1) % p]-x) % period for i,x in enumerate(key))
                 for key in orbit_options)
    best_common = 0
    for masks in orbit_options.values():
        partial = {0}
        for _ in placement:
            partial = {occupied | mask for occupied in partial for mask in masks}
        best_common = max(best_common, max(mask.bit_count() for mask in partial))
    return dict(order=p, delta=nonsquare(p), generator=generator, bose_marks=D, ruler=R,
                diameter=R[-1], single_chart_minimum_diameter=single,
                generators_up_to_translation_and_reflection=len(orbit_options),
                maximum_covered_with_common_generator=best_common,
                pieces=[dict(multiplier=u, translation=t, marks=sets[u,t]) for u,t in placement])

def main():
    samples = [chart_sample(*row) for row in SAMPLES]
    assert [x['single_chart_minimum_diameter'] for x in samples] == [28,74,111]
    assert [x['maximum_covered_with_common_generator'] for x in samples] == [7,10,12]
    # Enumerating all normalized 7-mark subsets of [0,24] suffices for a lower bound of 25.
    for tail in combinations(range(1,25),6):
        assert len({b-a for a,b in combinations((0,)+tail,2)}) < 21
    overlaps = {p:check_overlaps(p) for p in odd_primes(47)}
    ranks = {p:switch_nullity(p) for p in odd_primes(257)}
    assert set(ranks.values()) == {2}
    result = {'samples':samples, 'generic_phase_intersection_counts':overlaps,
              'binary_switch_nullity':ranks, 'seven_mark_lower_check':comb(24,6)}
    print(json.dumps(result,sort_keys=True,indent=2))

if __name__ == '__main__':
    main()
