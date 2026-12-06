"""Exhaustively check the affine Sidon-block extension on small finite examples."""

from fractions import Fraction
from itertools import combinations
from math import ceil, floor, isqrt


def positive_differences(values):
    ordered = sorted(values)
    return [b - a for a, b in combinations(ordered, 2)]


def is_sidon(values):
    differences = positive_differences(values)
    return len(set(differences)) == len(differences) and 0 not in differences


def modular_sidon(block, prime):
    differences = [(a - b) % prime for a in block for b in block if a != b]
    return len(set(differences)) == len(differences) and 0 not in differences


def find_block(prime, size):
    """Normalize by 0 and 1 and take the first cyclic Sidon block of the given size."""
    for tail in combinations(range(2, prime), size - 2):
        block = (0, 1, *tail)
        if modular_sidon(block, prime):
            return block
    raise ValueError("No normalized modular Sidon block of the requested size.")


def maximum_survivors(lift, forbidden):
    for size in range(len(lift), 0, -1):
        for subset in combinations(lift, size):
            if forbidden.isdisjoint(positive_differences(subset)):
                return subset
    return ()


def verify_case(prime, prefix, block):
    assert prime >= 2 and all(prime % i for i in range(2, isqrt(prime) + 1))
    assert is_sidon(prefix) and min(prefix) >= 0 and modular_sidon(block, prime)
    assert len(block) == len(set(block)) and all(0 <= b < prime for b in block)
    forbidden = set(positive_differences(prefix))
    size = len(block)
    weighted = sum(prime - d for d in forbidden if d < prime)
    expectation = Fraction(size * (size - 1) * weighted, prime * (prime - 1))
    edge_cap = floor(expectation)
    guaranteed = max(size - edge_cap, ceil(Fraction(size ** 2, size + 2 * edge_cap)))

    total_edges = 0
    minimum_edges = size ** 2
    best = ()
    best_with_cap = ()
    for u in range(1, prime):
        for v in range(prime):
            lift = tuple(sorted((u * b + v) % prime for b in block))
            edges = sum(d in forbidden for d in positive_differences(lift))
            total_edges += edges
            minimum_edges = min(minimum_edges, edges)
            survivors = maximum_survivors(lift, forbidden)
            if len(survivors) > len(best):
                best = survivors
            if edges <= edge_cap and len(survivors) > len(best_with_cap):
                best_with_cap = survivors

    assert Fraction(total_edges, prime * (prime - 1)) == expectation
    assert minimum_edges <= edge_cap and len(best_with_cap) >= guaranteed
    high = max(prefix)
    offset = high + max(high, prime - 1) + 1
    extension = sorted((*prefix, *(offset + s for s in best_with_cap)))
    assert is_sidon(extension)
    values = (prime, size, len(prefix), expectation, minimum_edges,
              guaranteed, len(best_with_cap), len(best))
    print(*values, sep="\t")


if __name__ == "__main__":
    print("p\tm\tk\texpected_edges\tmin_edges\tguarantee\tbest_with_cap\tbest")
    cases = [
        (2, (0,), (0,)),
        (7, (0, 1, 3), (0, 1, 3)),
        (13, (0, 1, 3, 9), (0, 1, 3, 9)),
        (31, (0, 1, 4, 6), find_block(31, 6)),
        (37, (0, 1, 4, 10, 12), find_block(37, 6)),
        (13, (0, 13, 31), (0, 1, 3, 9)),
    ]
    for case in cases:
        verify_case(*case)
