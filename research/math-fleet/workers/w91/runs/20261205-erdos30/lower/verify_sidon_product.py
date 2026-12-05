#!/usr/bin/env python3
"""Check the finite product, arbitrary-fiber, and wrapped-difference statements."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json


def sidon(points, add):
    pairs = list(combinations_with_replacement(points, 2))
    return len({add(x, y) for x, y in pairs}) == len(pairs)


def subsets(points):
    for size in range(len(points) + 1):
        yield from combinations(points, size)


def relation_summary(sources, layers):
    grid = list(product(sources, layers))
    total = 0
    accepted = 0
    maximum = 0
    for selected in subsets(grid):
        total += 1
        chosen = set(selected)
        no_rectangle = all(
            not all((a, b) in chosen for a in rows for b in columns)
            for rows in combinations(sources, 2) for columns in combinations(layers, 2)
        )
        actual = sidon(selected, lambda x, y: (x[0]+y[0], x[1]+y[1]))
        horizontal = [a[0]-b[0] for a in selected for b in selected if a != b and a[1] == b[1]]
        assert actual == no_rectangle == (len(horizontal) == len(set(horizontal)))
        if actual:
            accepted += 1
            maximum = max(maximum, len(selected))
            assert len(selected) <= len(sources) + comb(len(layers), 2)
            assert len(selected) * (len(selected)-len(sources)) <= len(sources)*len(layers)*(len(layers)-1)
    if len(sources) >= comb(len(layers), 2):
        assert maximum == len(sources) + comb(len(layers), 2)
    return {"grid": [len(sources), len(layers)], "patterns": total, "sidon_patterns": accepted,
            "maximum": maximum}


def arbitrary_fibers():
    # The source labels are not a Sidon set. The criterion only needs Sidon labels for layers.
    grid = list(product(range(4), (0, 1, 3)))
    cases = 0
    for selected in subsets(grid):
        actual = sidon(selected, lambda x, y: (x[0]+y[0], x[1]+y[1]))
        horizontal = [a[0]-b[0] for a in selected for b in selected if a != b and a[1] == b[1]]
        assert actual == (len(horizontal) == len(set(horizontal)))
        cases += 1
    return cases


def check_integer_intervals():
    n = 15
    accepted = 0
    checks = 0
    for xs in subsets(range(1, n+1)):
        if not sidon(xs, lambda a, b: a+b):
            continue
        accepted += 1
        for h in range(1, n+2):
            counts = Counter(x % h for x in xs)
            assert sum(comb(k, 2) for k in counts.values()) <= (n-1)//h
            assert len(xs)*(len(xs)-len(counts)) <= 2*len(counts)*((n-1)//h)
            checks += 1
    wrapped = [x for x in range(12) if x % 3 in (0, 1) and x % 4 in (0, 1)]
    assert wrapped == [0, 1, 4, 9] and sidon(wrapped, lambda x, y: x+y)
    return {"length": n, "subsets": 2**n, "sidon_subsets": accepted, "residue_checks": checks,
            "sharp_two_lift_example": wrapped}


if __name__ == "__main__":
    print(json.dumps({"products": [relation_summary((0, 1, 4, 9), (0, 1, 3)),
                                  relation_summary((0, 1, 4, 9), (0, 1, 4, 9))],
                      "arbitrary_fiber_patterns": arbitrary_fibers(),
                      "integer_occupancy": check_integer_intervals()}, indent=2))
