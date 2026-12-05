"""Exact upper bound for the mass covered by finitely many mixed odd moduli."""

from fractions import Fraction
from functools import cache
from math import gcd, lcm, prod


ANCHORS = (15, 21, 33, 39, 51, 57, 69, 87, 93, 35, 55, 65, 85, 95)
CUTOFF = 192
TARGET = 50


@cache
def factor(n):
    factors = []
    p = 3
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            factors.append((p, e))
        p += 2
    if n > 1:
        factors.append((n, 1))
    return factors


def weight(n):
    return Fraction(1, prod((p - 1) ** e for p, e in factor(n)))


def main():
    size = 1 << len(ANCHORS)
    candidates = []
    for n in range(3, CUTOFF**2 + 1, 2):
        if n not in ANCHORS and len(factor(n)) >= 2:
            w = weight(n)
            if w >= Fraction(1, CUTOFF):
                candidates.append((n, w))

    def coprimes(n):
        return sum(1 << j for j, a in enumerate(ANCHORS) if gcd(a, n) == 1)

    # Inclusion-exclusion for the complement of the aligned anchor cylinders.
    # The zeta transform adds the signed intersections over all submasks.
    complement = []
    for mask in range(size):
        common_period = lcm(*(a for j, a in enumerate(ANCHORS) if mask >> j & 1))
        complement.append((-1) ** mask.bit_count() * weight(common_period))
    for j in range(len(ANCHORS)):
        for mask in range(size):
            if mask >> j & 1:
                complement[mask] += complement[mask ^ (1 << j)]

    # For the 3p anchors with distinct p>3, the remaining 3 digit has two
    # values. Within either value the p coordinates are independent.
    pairs = {j: a // 3 for j, a in enumerate(ANCHORS)
             if a % 3 == 0 and factor(a // 3) == [(a // 3, 1)] and a // 3 != 3}
    pairs_mask = sum(1 << j for j in pairs)
    miss = {0: Fraction(1)}
    for j, p in pairs.items():
        miss.update({mask | (1 << j): q * Fraction(p - 2, p - 1)
                     for mask, q in list(miss.items())})

    def two_rows(mask):
        best = Fraction(0)
        left = mask
        while True:
            best = max(best, 1 - (miss[left] + miss[mask ^ left]) / 2)
            if left == 0:
                return best
            left = (left - 1) & mask

    anchor_bound = [Fraction(0)] * size
    for mask in range(1, size):
        anchor_bound[mask] = min(
            anchor_bound[mask ^ (1 << j)] + weight(a) * complement[mask & coprimes(a)]
            for j, a in enumerate(ANCHORS)
            if mask >> j & 1
        )
        if mask & pairs_mask == mask:
            anchor_bound[mask] = min(anchor_bound[mask], two_rows(mask))

    candidates = [(coprimes(n), w) for n, w in candidates]
    best = {}
    for mask in range(size):
        scores = sorted((w * complement[mask & allowed] for allowed, w in candidates),
                        reverse=True)
        total = anchor_bound[mask]
        for count, score in enumerate(scores, start=mask.bit_count() + 1):
            assert score >= Fraction(1, CUTOFF), "increase the enumeration cutoff"
            total += score
            if count >= TARGET:
                best[count] = max(best.get(count, (Fraction(0), 0)), (total, mask))
            if count == TARGET + 1:
                break
        assert count == TARGET + 1, "the enumeration must cover every requested count"

    assert best[TARGET][0] == Fraction(1024016841539, 1027320053760) < 1
    for count in sorted(best):
        bound, mask = best[count]
        print(f"{count}: {bound} ({float(bound):.10f}), maximizing anchor mask {mask}")


if __name__ == "__main__":
    main()
