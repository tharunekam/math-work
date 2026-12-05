"""Check certified small-cutoff rows against exact finite Euler probabilities."""

import argparse
import json
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path


def patterns(primes):
    states = [(Fraction(1), 1)]
    for p in primes:
        factor = Fraction(p - 1, p)
        states = ([(r, w * (p - 1)) for r, w in states]
                  + [(r * factor, w) for r, w in states])
    return sorted(states)


def below(x, left, right, total_right):
    # For increasing left ratio, the admissible prefix in right only shrinks.
    end = len(right)
    mass = total_right
    numerator = 0
    for v, weight in left:
        vn = v.numerator * x.denominator
        vd = v.denominator * x.numerator
        while end:
            r, w = right[end - 1]
            if vn * r.numerator < vd * r.denominator:
                break
            mass -= w
            end -= 1
        numerator += weight * mass
    return numerator


def check(row):
    k = row['k']
    cutoff = row['P']
    numerator, denominator = row['power']
    assert cutoff**denominator <= 2**(numerator*k) < (cutoff+1)**denominator
    primes = [p for p in range(2, cutoff+1)
              if all(p % q for q in range(2, isqrt(p)+1))]
    assert len(primes) == row['prime_count']
    # Enumerate the excess outside the two reusable tables to bound memory.
    extra = max(0, len(primes) - 32)
    mid = (len(primes)+extra)//2
    prefixes = patterns(primes[:extra])
    left = patterns(primes[extra:mid])
    right = patterns(primes[mid:])
    total_right = prod(primes[mid:])
    denominator = prod(primes)
    h = Fraction(1, 2**k)
    for centre in (Fraction(3, 4), Fraction(5, 8)):
        cdfs = [0, 0, 0]
        for prefix, weight in prefixes:
            if prefix < centre-h:
                # This whole block lies below both half-windows.
                continue
            for j in range(3):
                threshold = (centre+(j-1)*h) / prefix
                cdfs[j] += weight * below(threshold, left, right, total_right)
        for side, (lo, hi) in enumerate(zip(cdfs, cdfs[1:])):
            exact = Fraction(hi-lo, denominator) / h
            lower, upper = map(Fraction, row['bounds_for_mass_over_h'][str(centre)][side])
            assert lower <= exact <= upper, (k, centre, side, lower, exact, upper)
    print(f'k={k}: four exact rational half-window sums enclosed', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('transcript', type=Path)
    parser.add_argument('--max-k', type=int, default=12)
    args = parser.parse_args()
    counts = 0
    with args.transcript.open() as data:
        for line in data:
            row = json.loads(line)
            if row['k'] <= args.max_k:
                check(row)
                counts += 1
    assert counts > 0
