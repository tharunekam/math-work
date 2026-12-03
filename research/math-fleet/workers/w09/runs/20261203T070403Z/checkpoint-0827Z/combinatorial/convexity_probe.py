"""Exact finite probes of possible proof lemmas, not of the conjecture.

The search subtask owns the target coefficient evaluator. This script checks
whether its symmetrized fixed-exponent kernel has a stronger convexity useful
for a probabilistic argument. A found obstruction is reported exactly.
"""

from functools import lru_cache
from itertools import permutations
from math import comb
import json


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, length - 1):
                yield (first,) + rest


def kernel(alpha, m):
    total = 0
    used = 0
    result = 1
    for a, b in zip(reversed(alpha[1:]), reversed(m[1:])):
        total += a
        if total - used < b:
            return 0
        result *= comb(total - used, b)
        used += b
    return result


@lru_cache(None)
def orbit_kernel(alpha, m):
    """Labeled permutation sum, with multiplicities (no division by n!)."""
    return sum(kernel(p, m) for p in permutations(alpha))


def midpoint_probe(n, degree):
    points = list(compositions(degree, n))
    for m in points:
        vals = {a: orbit_kernel(tuple(sorted(a)), m) for a in points}
        for index, a in enumerate(points):
            for b in points[index + 1:]:
                if any((x + y) % 2 for x, y in zip(a, b)):
                    continue
                mid = tuple((x + y) // 2 for x, y in zip(a, b))
                if 2 * vals[mid] > vals[a] + vals[b]:
                    return {
                        "n": n,
                        "degree": degree,
                        "m": m,
                        "a": a,
                        "b": b,
                        "midpoint": mid,
                        "kernel_a": vals[a],
                        "kernel_b": vals[b],
                        "kernel_midpoint": vals[mid],
                    }
    return None


if __name__ == "__main__":
    print(json.dumps({"convexity_obstruction": midpoint_probe(3, 12)}, indent=2))
