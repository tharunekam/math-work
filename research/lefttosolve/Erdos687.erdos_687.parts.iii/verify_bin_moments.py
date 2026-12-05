"""Reproduce the mass-transfer certificate and check every stated equality."""

from bisect import bisect_right
from collections import Counter
from math import isqrt


def primes_to(limit):
    mask = bytearray([1]) * (limit + 1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if mask[p]:
            mask[p * p::p] = bytes(len(mask[p * p::p]))
    return [p for p, prime in enumerate(mask) if prime]


def verify():
    height, cutoff, level = 100_000, 10_000, 25_000
    ends = (75_000, 87_500, height)
    primes = primes_to(height)
    split = bisect_right(primes, cutoff)
    small, large = primes[:split], primes[split:]
    survivors = [1, *large]
    pairs = [(p, q) for i, p in enumerate(small) if p * p < height
             for q in small[i + 1:] if level < p * q <= height]
    assert len(pairs) >= len(survivors)
    mass = [0] + [1] * height
    for s, (p, q) in zip(survivors, pairs):
        mass[s] -= 1
        mass[p * q] -= 1
        mass[p] += 1
        mass[q] += 1

    def available(r, lo, hi):
        return large[bisect_right(large, lo // r):bisect_right(large, hi // r)]

    first = ends[0]
    donors = {r: available(r, 0, first) for r in range(2, first // cutoff + 1)}
    deficits = []
    arrivals = Counter()
    for lo, hi in zip(ends, ends[1:]):
        needed = hi - lo - sum(mass[lo + 1:hi + 1])
        assert needed >= 0
        deficits.append(needed)
        recipients = {r: available(r, lo, hi) for r in donors}
        # Fill each eligible site once before using it a second time.
        while needed:
            moved = 0
            for r, destinations in recipients.items():
                for dest in destinations:
                    if not needed or not donors[r]:
                        break
                    source = donors[r].pop()
                    assert mass[r * source] == 1
                    mass[r * source] -= 1
                    mass[r * dest] += 1
                    arrivals[r * dest] += 1
                    needed -= 1
                    moved += 1
            assert moved > 0

    assert min(mass) >= 0
    assert sum(mass[n] for n in survivors) == 0
    totals = [sum(mass[lo + 1:hi + 1]) for lo, hi in zip((0, *ends[:-1]), ends)]
    assert totals == [hi - lo for lo, hi in zip((0, *ends[:-1]), ends)]
    smooth = bytearray([1]) * (level + 1)
    for prime in large:
        if prime > level:
            break
        smooth[prime::prime] = bytes(len(smooth[prime::prime]))
    for d in range(1, level + 1):
        if smooth[d]:
            assert sum(mass[d::d]) == height // d
    print(f"Semiprime pairs {len(pairs)}, survivors {len(survivors)}, final survivor mass 0")
    print(f"Repaired deficits {deficits}, final bin totals {totals}")
    print(f"Maximum repairs per recipient {max(arrivals.values())}")
    print(f"Confirmed smooth divisor counts {sum(smooth[1:])}")


if __name__ == "__main__":
    verify()
