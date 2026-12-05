"""Independent exact coverage and hole-to-divisor bounds for Erdős 7 repair seeds."""

from fractions import Fraction
from itertools import combinations
from math import prod


ODD_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29)


def coverage_upper_bound(rank, first_power_only):
    primes = ODD_PRIMES[:rank]
    sizes = [p - 1 for p in primes]
    full = (1 << rank) - 1
    box_level_one = prod(sizes)
    leaves = range(1, rank)

    # Distinct odd semiprimes 3q land in one of the two 3-digits.
    star_misses = []
    for partition in range(1 << (rank - 1)):
        cells = sum(
            prod(sizes[j] - int((partition >> (j - 1)) & 1 == color) for j in leaves)
            for color in (0, 1)
        )
        star_misses.append(cells)
    bound = Fraction(box_level_one - min(star_misses), box_level_one)
    previous = [1 | (1 << j) for j in leaves]

    def miss(active):
        free = full ^ active
        edges = [e for e in previous if e & active == 0]
        miss_count = 0
        # bitmask 'chosen' gives the primes whose coordinate equals the aligned anchor digit.
        chosen = free
        while True:
            if all(chosen & e != e for e in edges):
                miss_count += prod(sizes[j] - 1 for j in range(rank)
                                   if (free ^ chosen) & (1 << j))
            if not chosen:
                break
            chosen = (chosen - 1) & free
        return Fraction(miss_count, prod(sizes[j] for j in range(rank) if free & (1 << j)))

    pairs = sorted(combinations(leaves, 2),
                   key=lambda ij: (prod(sizes[i] for i in ij), prod(primes[i] for i in ij)))
    for i, j in pairs:
        active = (1 << i) | (1 << j)
        bound += miss(active) / (sizes[i] * sizes[j])
        previous.append(active)

    for active in range(1, full + 1):
        support = [i for i in range(rank) if active & (1 << i)]
        if len(support) < 2:
            continue
        weight = prod(Fraction(1, sizes[i] if i == 0 and first_power_only else sizes[i] - 1)
                      for i in support)
        if len(support) == 2:
            weight -= Fraction(1, prod(sizes[i] for i in support))
        bound += miss(active) * weight
    return bound


if __name__ == "__main__":
    for rank in range(1, 10):
        first_power_only = rank > 4
        upper = coverage_upper_bound(rank, first_power_only)
        # For e >= 1, d^e/(e+1) >= d/2 whenever d >= 2.
        box_divisors = Fraction(prod(p - 1 for p in ODD_PRIMES[:rank]), 2**rank)
        ratio = (1 - upper) * box_divisors
        assert ratio >= 1
        limits = "smallest exponent one" if first_power_only else "all exponents"
        print(f"{rank} | {limits} | {upper} | {box_divisors} | {ratio}")

