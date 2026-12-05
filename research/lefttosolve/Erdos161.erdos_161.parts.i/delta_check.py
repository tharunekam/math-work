"""Exact homogeneous-set sizes for colourings defined by two first-difference tables."""

from functools import cache
from itertools import combinations, product


def largest(dimension, ascending, descending, colour):
    """Split at the largest available coordinate and optimize each side."""
    @cache
    def solve(coordinates):
        if not coordinates:
            return 1
        pivot = coordinates[-1]
        lower = coordinates[:-1]
        left = tuple(i for i in lower if ascending[i, pivot] == colour)
        right = tuple(i for i in lower if descending[i, pivot] == colour)
        return max(solve(lower), solve(left) + solve(right))

    return solve(tuple(range(dimension)))


def brute_force(dimension, ascending, descending, colour):
    """Independent check using every subset of the binary-string vertex set."""
    vertices = range(2**dimension)
    forbidden_triples = []
    for x, y, z in combinations(vertices, 3):
        first = (x ^ y).bit_length() - 1
        second = (y ^ z).bit_length() - 1
        if first < second:
            triple_colour = ascending[first, second]
        else:
            triple_colour = descending[second, first]
        if triple_colour != colour:
            forbidden_triples.append((1 << x) | (1 << y) | (1 << z))

    return max(mask.bit_count() for mask in range(1 << len(vertices))
               if all(mask & triple != triple for triple in forbidden_triples))


def main():
    for dimension in range(1, 5):
        pairs = list(combinations(range(dimension), 2))
        best = 2**dimension
        for entries in product(range(4), repeat=len(pairs)):
            ascending = {p: v // 2 for p, v in zip(pairs, entries)}
            descending = {p: v % 2 for p, v in zip(pairs, entries)}
            sizes = [largest(dimension, ascending, descending, b) for b in (0, 1)]
            assert (sizes[0] - 1) * (sizes[1] - 1) >= dimension
            if dimension <= 3:
                assert sizes == [brute_force(dimension, ascending, descending, b)
                                 for b in (0, 1)]
            best = min(best, max(sizes))
        print(f"{dimension} coordinates, {4**len(pairs)} rules, minimum maximum size {best}")


if __name__ == "__main__":
    main()
