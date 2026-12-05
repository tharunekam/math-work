"""Bound arbitrary exponents by summing their geometric weights within each prime support."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from period_crosscheck import PRIMES, SIZES, misses


def support_bound(caps):
    """A cap of None allows arbitrarily high exponents of that prime."""
    vertices = frozenset(range(len(caps)))
    leaves = range(1, len(caps))
    first_cells = prod(SIZES[v] for v in vertices)
    misses_by_split = []
    for split in product((0, 1), repeat=len(leaves)):
        misses_by_split.append(sum(
            prod(SIZES[v] - int(color == branch) for v, color in zip(leaves, split))
            for branch in (0, 1)
        ))
    bound = 1 - Fraction(min(misses_by_split), first_cells)
    earlier = [(0, v) for v in leaves]

    def miss_on_complement(support):
        free = vertices - support
        edges = frozenset((u, v) for u, v in earlier if u in free and v in free)
        return Fraction(misses(free, edges), prod(SIZES[v] for v in free))

    other_pairs = sorted(combinations(leaves, 2), key=lambda pair:
                         (prod(SIZES[v] for v in pair), prod(PRIMES[v] for v in pair)))
    for i, j in other_pairs:
        bound += miss_on_complement({i, j}) / (SIZES[i] * SIZES[j])
        earlier.append((i, j))

    factors = []
    for v, cap in enumerate(caps):
        d = SIZES[v]
        limit = Fraction(1, d - 1)
        factors.append(limit if cap is None else limit * (1 - Fraction(1, d)**cap))
    for size in range(2, len(caps) + 1):
        for support in combinations(sorted(vertices), size):
            mass = prod(factors[v] for v in support)
            if size == 2:
                # The pair with both exponents one was already charged as an anchor.
                mass -= Fraction(1, prod(SIZES[v] for v in support))
            bound += mass * miss_on_complement(set(support))
    return bound


if __name__ == "__main__":
    from period_crosscheck import count_period
    for vertex in range(9):
        caps = [1] * 9
        caps[vertex] = 2
        assert support_bound(caps) == count_period(vertex)[2]
    unrestricted_later_primes = support_bound([1] + [None] * 8)
    assert unrestricted_later_primes == Fraction(497015743244033, 522391480934400)
    print("Caps 1, inf, inf, inf, inf, inf, inf, inf, inf:", unrestricted_later_primes)

