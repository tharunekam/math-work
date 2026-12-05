"""Independent integer-cell cross-check of the nine-prime CRT template bounds."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29)
SIZES = tuple(p - 1 for p in PRIMES)
VERTICES = frozenset(range(len(PRIMES)))


@cache
def misses(vertices, edges):
    """Count assignments avoiding every aligned pair, by conditioning at one vertex."""
    if not edges:
        return prod(SIZES[v] for v in vertices)
    neighbors = {v: set() for v in vertices}
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    pivot = max(sorted(vertices), key=lambda v: len(neighbors[v]))
    rest = vertices - {pivot}
    next_edges = frozenset((u, v) for u, v in edges if pivot not in (u, v))
    # Pivot differs from its anchor digit. Edges at the pivot then impose no restriction.
    different = (SIZES[pivot] - 1) * misses(rest, next_edges)
    # Pivot equals its anchor digit. Every neighbor must then differ from its own anchor.
    nonneighbors = rest - neighbors[pivot]
    last_edges = frozenset((u, v) for u, v in next_edges if u in nonneighbors and v in nonneighbors)
    equal = prod(SIZES[v] - 1 for v in neighbors[pivot]) * misses(nonneighbors, last_edges)
    return different + equal


def first_star_misses():
    """Minimum missed first-digit cells over feasible assignments of the eight 3q edges."""
    miss = []
    for assignment in product((0, 1), repeat=8):
        total = 0
        for ternary_cell in (0, 1):
            total += prod(SIZES[i] - int(group == ternary_cell)
                          for i, group in enumerate(assignment, start=1))
        miss.append(total)
    return min(miss)


def count_period(square_vertex):
    first_cells = prod(SIZES)
    box = first_cells * SIZES[square_vertex]
    previous = [(0, j) for j in range(1, len(PRIMES))]
    first_cost = (first_cells - first_star_misses()) * SIZES[square_vertex]
    covered = first_cost
    remaining_pairs = sorted(combinations(range(1, len(PRIMES)), 2),
                             key=lambda ij: (prod(SIZES[i] for i in ij),
                                             prod(PRIMES[i] for i in ij)))

    def contribution(active, denominator):
        free = VERTICES - active
        edges = frozenset((u, v) for u, v in previous if u in free and v in free)
        free_cells = prod(SIZES[v] for v in free)
        copies, remainder = divmod(box, denominator * free_cells)
        assert remainder == 0
        return copies * misses(free, edges)

    for i, j in remaining_pairs:
        covered += contribution({i, j}, SIZES[i] * SIZES[j])
        previous.append((i, j))
    pair_cost = covered
    ranges = [range(3) if v == square_vertex else range(2) for v in sorted(VERTICES)]
    tail_count = 0
    for powers in product(*ranges):
        active = {i for i, e in enumerate(powers) if e}
        if len(active) < 2 or sum(powers) == 2:
            continue
        denominator = prod(size**e for size, e in zip(SIZES, powers))
        covered += contribution(active, denominator)
        tail_count += 1
    assert len(previous) == 36 and tail_count == 721
    return (Fraction(first_cost, box), Fraction(pair_cost, box), Fraction(covered, box),
            box, box - covered)


if __name__ == "__main__":
    for vertex, p in enumerate(PRIMES):
        star, pairs, upper, cells, missed = count_period(vertex)
        assert star == Fraction(35659, 101376) and pairs == Fraction(5211419, 9461760)
        assert missed > 0
        print(p, upper, cells, missed)
