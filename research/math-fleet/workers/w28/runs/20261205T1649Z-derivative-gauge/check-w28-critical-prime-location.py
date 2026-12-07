"""Finite exact checks for critical-prime-location-and-parent-packing.md."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod
import json


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
WHEEL = 6


@lru_cache(maxsize=None)
def wheel_capacity(modulus, count):
    """Maximum coprime entries among count consecutive integers."""
    periods, remainder = divmod(count, modulus)
    phi = sum(gcd(i, modulus) == 1 for i in range(modulus))
    tail = max(sum(gcd(i + j, modulus) == 1 for j in range(remainder))
               for i in range(modulus))
    return periods * phi + tail


def labels():
    pool = [(1, 1, 1)]
    for p in PRIMES:
        pool = ([(m, phi, wt * (p - 1)) for m, phi, wt in pool]
                + [(m * p, phi * (p - 1), wt) for m, phi, wt in pool])
    assert sum(wt for _, _, wt in pool) == prod(PRIMES)
    return [(m, F(phi, m), wt) for m, phi, wt in pool]


def check_deletion(data, x, q, left, right, stats):
    band = [p for p in PRIMES if q <= p < 2 * q]
    low, high = x + F(left, q*q), x + F(right, q*q)
    direct, inverse, unrestricted = 0, 0, 0
    for m, ratio, weight in data:
        if low <= ratio <= high:
            marks = sum(m % p == 0 for p in band)
            direct += weight * marks
            stats["multi_mark_hits"] += marks > 1
        hits = [p for p in band if low <= ratio * F(p-1, p) <= high]
        if not hits:
            continue
        stats["retained_hits"] += 1
        for p in hits:
            if m % p:
                assert weight % (p - 1) == 0
                inverse += weight // (p-1)
            unrestricted += F(weight, p-1)
        if ratio > high:
            first, last = ratio/(ratio-low), ratio/(ratio-high)
            assert hits == [p for p in band if first <= p <= last]
            length = last - first
            assert length == ratio*(high-low)/((ratio-low)*(ratio-high))
            expected = wheel_capacity(WHEEL, 1 + length.numerator // length.denominator)
            assert len(hits) <= expected
            stats["inverse_interval_checks"] += 1
    assert direct == inverse <= unrestricted
    stats["positive_deletion_cases"] += direct > 0
    stats["deletion_cases"] += 1


def check_parent_families(data, x, scale, intervals, lower, upper, stats):
    weighted, parent_mass, harmonic_max = F(0), F(0), F(0)
    bins = [p for p in PRIMES if scale <= p < 2*scale
            and any(a <= F(p, scale) <= b for a, b in intervals)]
    for a, ratio, _ in data:
        if ratio <= x or a > scale**3:
            continue
        center = ratio/(ratio-x)
        if not any(start-upper/scale <= center/scale <= end
                   for start, end in intervals):
            assert not any(lower <= p-center <= upper for p in bins)
            continue
        parent_mass += F(1, a)
        harmonic = F(0)
        for p in bins:
            delta = p-center
            if not lower <= delta <= upper or any(a % t == 0 for t in PRIMES if t >= p):
                continue
            child = ratio*F(p-1, p)
            assert 1/(child-x) == p/((ratio-x)*delta)
            assert a*p*(child-x) == a*(ratio-x)*delta
            harmonic += 1/delta
            stats["positive_ordered_edges"] += 1
        harmonic_max = max(harmonic_max, harmonic)
        weighted += harmonic/a
    assert weighted <= harmonic_max * parent_mass
    stats["parent_families"] += 1
    stats["positive_parent_families"] += weighted > 0


def main():
    stats = Counter()
    data = labels()
    for x in (F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(5, 6)):
        for scale in (5, 7, 11, 13):
            for left, right in ((-1, 1), (0, 1), (1, 3), (-3, -1), (-5, 4)):
                check_deletion(data, x, scale, left, right, stats)
            for intervals in ([(F(1), F(2))], [(F(1), F(4, 3)), (F(5, 3), F(2))]):
                check_parent_families(data, x, scale, intervals, F(1, 4), F(scale, 4), stats)
    assert stats["multi_mark_hits"] and stats["positive_parent_families"]
    print(json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    main()
