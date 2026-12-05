"""Count the fifteen semiprime cylinders incident with the first two primes jointly."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from period_crosscheck import PRIMES, SIZES, VERTICES, misses
from period_geometric_tail import support_bound


def two_star_miss_cells():
    # Rename the distinguished (3,5) pair to (0,0).
    states = [(a, b) for a, b in product(range(2), range(4)) if (a, b) != (0, 0)]
    # For leaf j, the two incident pairs specify a ternary color u and quinary color v.
    # In case of two simultaneous matches, at most two digits of leaf j are covered.
    factors = [
        [[tuple(d - int(a == u) - int(b == v) for a, b in states)
          for v in range(4)] for u in range(2)]
        for d in SIZES[2:]
    ]

    def minimum(j, largest_color, cells):
        if j == len(factors):
            return sum(cells)
        # Nonzero quinary colors are interchangeable. Introduce them in first-use order.
        return min(
            minimum(j + 1, max(largest_color, v),
                    tuple(c * f for c, f in zip(cells, factors[j][u][v])))
            for u in range(2) for v in range(min(largest_color + 2, 4))
        )

    return minimum(0, 0, (1,) * len(states))


def improved_pair_bound():
    all_cells = prod(SIZES)
    upper = 1 - Fraction(two_star_miss_cells(), all_cells)
    earlier = [(u, v) for u, v in combinations(sorted(VERTICES), 2) if u <= 1]
    later = sorted(combinations(range(2, 9), 2),
                   key=lambda pair: (prod(SIZES[v] for v in pair), prod(PRIMES[v] for v in pair)))
    for i, j in later:
        free = VERTICES - {i, j}
        disjoint = frozenset((u, v) for u, v in earlier if u in free and v in free)
        upper += Fraction(misses(free, disjoint), all_cells)
        earlier.append((i, j))
    assert len(earlier) == 36
    return upper


if __name__ == "__main__":
    new_pairs = improved_pair_bound()
    assert new_pairs == Fraction(37067813, 68124672)
    previous_pairs = Fraction(5211419, 9461760)
    caps = [2, 1, 1, 1, 1, None, None, None, None]
    bound = support_bound(caps) - previous_pairs + new_pairs
    assert bound == Fraction(32677796241439, 32832685670400)
    assert bound < 1
    unrestricted_tail = support_bound([None] * 9) - previous_pairs
    assert unrestricted_tail == Fraction(248191801422071, 244871006688000)
    assert unrestricted_tail > 1
    print("Joint two-star pair bound:", new_pairs)
    print("Caps [2,1,1,1,1,inf,inf,inf,inf]:", bound)
    print("Tail charge alone with all exponents unbounded:", unrestricted_tail)

