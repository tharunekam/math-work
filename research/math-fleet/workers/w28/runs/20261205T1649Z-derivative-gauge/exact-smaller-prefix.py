"""Exact finite Euler-product masses at the cutoff h^(-17/30)."""
import bisect
import json
import math
import sys
from fractions import Fraction

def primes_through(limit):
    return [p for p in range(2, limit + 1)
            if all(p % q for q in range(2, math.isqrt(p) + 1))]

def cutoff(k):
    # The floor is characterized using integer powers, including the exact boundary.
    low, high = 1, 1 << ((17 * k + 29) // 30)
    while low < high:
        middle = (low + high + 1) // 2
        if middle ** 30 <= 1 << (17 * k):
            low = middle
        else:
            high = middle - 1
    return low

def choices(primes, i=0, ratio=Fraction(1), weight=1):
    if i == len(primes):
        yield ratio, weight
        return
    p = primes[i]
    yield from choices(primes, i + 1, ratio, weight * (p - 1))
    yield from choices(primes, i + 1, ratio * Fraction(p - 1, p), weight)

def measure_windows(primes, windows):
    # An outcome has probability (product of p-1 over unselected p)/product of all p.
    # Intervals use a closed left endpoint and an open right endpoint.
    middle = (len(primes) + 1) // 2
    right = sorted(choices(primes[middle:]))
    ratios = []
    cumulative = [0]
    for ratio, weight in right:
        ratios.append(ratio)
        cumulative.append(cumulative[-1] + weight)
    del right
    totals = [0] * len(windows)
    endpoints = sorted({endpoint for window in windows for endpoint in window})
    lookup = {endpoint: index for index, endpoint in enumerate(endpoints)}
    pairs = [(lookup[left], lookup[right]) for left, right in windows]
    for ratio, weight in choices(primes[:middle]):
        positions = [bisect.bisect_left(ratios, endpoint / ratio)
                     for endpoint in endpoints]
        for i, (left, right) in enumerate(pairs):
            totals[i] += weight * (cumulative[positions[right]] - cumulative[positions[left]])
    denominator = math.prod(primes)
    assert cumulative[-1] == math.prod(primes[middle:])
    return [Fraction(total, denominator) for total in totals]

def run(k):
    primes = primes_through(cutoff(k))
    h = Fraction(1, 1 << k)
    centres = (Fraction(3, 4), Fraction(5, 8), Fraction(1, 2))
    windows = [window for x in centres for window in [(x - h, x), (x, x + h)]]
    result = measure_windows(primes, windows)
    if len(primes) <= 12:
        direct = [0] * len(windows)
        for x, weight in choices(primes):
            for i, (left, right) in enumerate(windows):
                if left <= x < right:
                    direct[i] += weight
        assert result == [Fraction(total, math.prod(primes)) for total in direct]
    return {"k": k, "prime_cutoff": cutoff(k), "number_of_primes": len(primes),
            "mass_over_h": {str(x): [str(result[2*i] / h), str(result[2*i+1] / h)]
                            for i, x in enumerate(centres)}}

if __name__ == "__main__":
    lo, hi = map(int, sys.argv[1:])
    if not 1 <= lo <= hi:
        raise ValueError("Expected two ordered positive dyadic exponents")
    for k in range(lo, hi + 1):
        print(json.dumps(run(k)), flush=True)
