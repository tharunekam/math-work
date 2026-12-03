"""Exact necessary-condition search for a cyclic STS(133) with balanced 13-point planes.

Uses only Python 3.10+ built-ins. Each of the four nontrivial cyclic subgroups
of order three in (Z/133)* is tested by one generator.
"""
from itertools import combinations
import json
from math import comb, gcd

V = 133
VALID = (0, 1, 3)


def intersection_size(a, b, shift):
    return (a & ((b >> shift) | (b << (V - shift)))).bit_count()


def trial(multiplier):
    assert multiplier != 1 and pow(multiplier, 3, V) == 1
    orbits = {tuple(sorted({x, multiplier * x % V, multiplier**2 * x % V})) for x in range(V)}
    cycles = sorted(o for o in orbits if len(o) == 3)
    masks = [sum(1 << x for x in o) for o in cycles]
    # Differences in the same multiplier orbit or its negative have the same autocorrelation.
    test_shifts = sorted({min(o[0], V - o[-1]) for o in orbits if o != (0,)})
    candidates = []
    for i, j, k, l in combinations(range(len(cycles)), 4):
        points = 1 | masks[i] | masks[j] | masks[k] | masks[l]
        if all(intersection_size(points, points, h) in VALID for h in test_shifts):
            candidates.append(points)
    compatible_pairs = sum(
        all(intersection_size(a, b, h) in VALID for h in range(V))
        for a, b in combinations(candidates, 2)
    )
    return dict(multiplier=multiplier, fixed_points=gcd(multiplier-1,V),
                normalized_planes_tested=comb(len(cycles),4),
                self_compatible=len(candidates), compatible_pairs=compatible_pairs)


if __name__ == '__main__':
    generators = [11, 30, 39, 64]
    roots = {u for u in range(2,V) if pow(u,3,V) == 1}
    assert {v for u in generators for v in (u,u*u%V)} == roots
    print(json.dumps([trial(u) for u in generators], indent=2))
