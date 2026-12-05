"""Replay the integer collision criterion on the old x=23, H=40 benchmark."""
from collections import Counter
from itertools import combinations, product
import json


def upper_bounds(n, p, energy):
    continuous = max(m for m in range(n + 1)
                     if (p * m - n) ** 2 <= (p - 1) * (p * energy - n * n))
    for m in reversed(range(n + 1)):
        q, r = divmod(n - m, p - 1)
        minimum = m * m + (p - 1) * q * q + (2 * q + 1) * r
        if minimum <= energy:
            return continuous, m
    raise AssertionError("no possible occupancy")


def verify_small_histograms():
    """Compute the constrained minimum directly for every small first entry."""
    total = 0
    for n in range(16):
        for p in range(2, 8):
            observed = [None] * (n + 1)
            for bars in combinations(range(n + p - 1), p - 1):
                offsets = (-1, *bars, n + p - 1)
                entries = [j - i - 1 for i, j in zip(offsets, offsets[1:])]
                m = entries[0]
                energy = sum(v * v for v in entries)
                if observed[m] is None or energy < observed[m]:
                    observed[m] = energy
                total += 1
            for m, actual in enumerate(observed):
                q, r = divmod(n-m, p-1)
                assert actual == m*m + (p-1)*q*q + (2*q+1)*r
    assert total == 245140


def replay(fixed_count):
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    certified = [0] * 7
    total = 0
    for a in product(*map(range, primes[:fixed_count])):
        sites = [i for i in range(1, 41)
                 if all(i % p != v for p, v in zip(primes, a))]
        differences = Counter(j - i for i, j in combinations(sites, 2))
        n = len(sites)
        bounds = [0] * 7
        for p in primes[fixed_count:]:
            energy = n + 2 * sum(f for h, f in differences.items() if h % p == 0)
            counts = Counter(i % p for i in sites)
            assert energy == sum(v * v for v in counts.values())
            continuous, integer = upper_bounds(n, p, energy)
            actual = max(counts.values(), default=0)
            assert actual <= integer <= continuous
            length_cap = (40 + p - 1) // p
            assert actual <= (length_cap + 1) // 2 <= length_cap
            for k, add in enumerate((continuous, integer, actual,
                                     min(continuous, length_cap),
                                     min(integer, length_cap),
                                     min(continuous, (length_cap + 1) // 2),
                                     min(integer, (length_cap + 1) // 2))):
                bounds[k] += add
        for k in range(7):
            certified[k] += int(bounds[k] < n)
        total += 1
    return dict(fixed=primes[:fixed_count], total=total,
                real=certified[0], integer=certified[1], exact_rows=certified[2],
                real_capped=certified[3], integer_capped=certified[4],
                real_parity_capped=certified[5], integer_parity_capped=certified[6])


if __name__ == "__main__":
    verify_small_histograms()
    results = [replay(k) for k in [3, 4, 5]]
    assert [(r["real"], r["integer"], r["exact_rows"]) for r in results] == [
        (0, 20, 26), (0, 206, 206), (680, 2310, 2310)]
    assert [(r["real_capped"], r["integer_capped"], r["real_parity_capped"],
             r["integer_parity_capped"]) for r in results] == [
        (0, 20, 2, 22), (0, 206, 58, 206), (680, 2310, 1918, 2310)]
    print(json.dumps(results, indent=2))
