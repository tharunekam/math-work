"""Verify the variance minimum, its equality cases and its prime-step corollary."""
import csv
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt, prod
from pathlib import Path


def prime_factors(n):
    return [p for p in range(2, n + 1)
            if n % p == 0 and all(p % d for d in range(2, isqrt(p) + 1))]


def weighted_divisors(factors):
    divisors = [(1, 1)]
    for q in factors:
        divisors = ([(e, w * (q - 2)) for e, w in divisors if q > 2]
                    + [(e * q, w) for e, w in divisors])
    return divisors


def check_shapes(n):
    factors = prime_factors(n)
    radical = prod(factors)
    divisors = weighted_divisors(factors)
    # A bit is set if the corresponding site is a unit after this shift.
    unit_masks = [sum(1 << j for j in range(n) if gcd(b + j, n) == 1)
                  for b in range(n)]
    residues = [(e, w, [sum(1 << j for j in range(r, n, e)) for r in range(e)])
                for e, w in divisors]

    def second_moment(mask):
        return sum((mask & units).bit_count() ** 2 for units in unit_masks)

    base = [second_moment((1 << h) - 1) for h in range(n + 1)]
    for mask in range(1 << n):
        h = mask.bit_count()
        penalty = 0
        balanced = True
        for e, w, classes in residues:
            a = h // e
            for row in classes:
                deviation = (mask & row).bit_count() - a
                penalty += w * deviation * (deviation - 1)
                if deviation not in (0, 1):
                    balanced = False
        observed = second_moment(mask) - base[h]
        assert observed * radical == n * penalty
        assert observed >= 0 and (observed == 0) == balanced
    return 1 << n


def exact_histogram(n, sites):
    return Counter(sum(gcd(b + t, n) == 1 for t in sites) for b in range(n))


def moments(hist):
    period = sum(hist.values())
    mean = Fraction(sum(k * count for k, count in hist.items()), period)
    return mean, Fraction(sum(k * k * count for k, count in hist.items()), period) - mean * mean


def check_general_step(n, p):
    old = exact_histogram(n, range(1, p))
    new = exact_histogram(n * p, range(1, p + 1))
    old_mean, old_variance = moments(old)
    mean, variance = moments(new)
    factors = prime_factors(n)
    assert old_mean == mean
    assert variance >= old_variance
    assert (variance > old_variance) == any(q < p for q in factors)


def check_convex_order():
    hist = defaultdict(dict)
    with (Path(__file__).with_name('diagonal-occupancy.csv')).open(newline='') as stream:
        for row in csv.DictReader(stream):
            hist[int(row['cutoff'])][int(row['units'])] = int(row['starts'])
    steps = 0
    comparisons = 0
    for p in range(7, 67):
        if prime_factors(p) != [p]:
            continue
        old, new = hist[p - 1], hist[p]
        assert sum(new.values()) == p * sum(old.values())
        mu, _ = moments(new)
        old_mu, _ = moments(old)
        assert mu == old_mu
        for t in range(1, max(max(old), max(new))):
            def value(h):
                return sum(max(k - t, 0) * count for k, count in h.items())
            assert value(new) > p * value(old)
            comparisons += 1
        steps += 1
    return steps, comparisons


def check_examples():
    interval = exact_histogram(15, range(7))
    shape = exact_histogram(15, (0, 1, 2, 4, 5, 8, 9))
    assert interval == {3: 6, 4: 7, 5: 2}
    assert shape == {2: 1, 3: 3, 4: 10, 5: 1}
    assert moments(interval) == moments(shape)
    for t, expected in ((3, (11, 12)), (4, (2, 1))):
        actual = tuple(sum(max(k-t, 0) * n for k, n in h.items()) for h in (interval, shape))
        assert actual == expected
    interval = exact_histogram(30030, range(16))
    shape = exact_histogram(30030, (*range(15), 17))
    assert tuple(interval[k] for k in range(7)) == (28, 1020, 6642, 12848, 8148, 1344, 0)
    assert tuple(shape[k] for k in range(7)) == (26, 990, 6657, 12968, 8028, 1326, 35)
    assert sum(interval.values()) == sum(shape.values()) == 30030
    assert moments(interval) == moments(shape) == (Fraction(3072, 1001), Fraction(4063278, 5010005))
    assert interval[0] > shape[0]

    # Integer sites may lie outside one period, including multiple sites at the same residue.
    for n in (1, 4, 6, 9, 10, 12, 15, 30):
        factors = prime_factors(n)
        radical = prod(factors)
        for sites in (range(-3, n + 5), [i*n for i in range(n + 2)]):
            excess = moments(exact_histogram(n, sites))[1] - moments(exact_histogram(n, range(len(sites))))[1]
            penalty = 0
            for e, weight in weighted_divisors(factors):
                counts = Counter(t % e for t in sites)
                a = len(sites) // e
                penalty += weight * sum((counts[r] - a) * (counts[r] - a - 1) for r in range(e))
            assert radical * excess == penalty >= 0


def main():
    check_examples()
    shapes = sum(check_shapes(n) for n in range(1, 16))
    primes = [p for p in range(2, 32) if prime_factors(p) == [p]]
    transitions = 0
    for n in range(1, 31):
        for p in primes:
            if n % p:
                check_general_step(n, p)
                transitions += 1
    steps, comparisons = check_convex_order()
    print(f'{shapes:,} shapes with exact equality checks; {transitions} modulus and prime transitions.')
    print('Both distribution counterexamples and all repeated-residue examples verified.')
    print(f'{comparisons} strict interior convex-order comparisons across {steps} diagonal prime steps.')


if __name__ == '__main__':
    main()
