"""Replay the supplier-path Euler bounds using exact integer arithmetic.

Run with Python 3.8+ and no external packages. The seven seeds are
IntegerCancellation.known in lemmas/IntegerListStart.lean.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt, prod
import json

FACTORS = (2, 4, 6, 8)
MAX_LENGTH = 6
SEEDS = (3, 5, 7, 19, 31, 223, 607)


@lru_cache(maxsize=None)
def least_divisor(value):
    for divisor in range(2, isqrt(value) + 1):
        if value % divisor == 0:
            return divisor
    return value


def trajectory(start, factors):
    vertices = [start]
    for factor in factors:
        vertices.append(factor * vertices[-1] - 1)
    return vertices


def first_barrier(start):
    value, depth = start, 0
    while least_divisor(value) == value:
        value = 2 * value - 1
        depth += 1
    return depth, value


def require(ok, label, start, factors):
    if not ok:
        raise ArithmeticError((label, start, factors))


def check_start(start, counts):
    prime_start = least_divisor(start) == start
    depth = first_barrier(start)[0] if prime_start else None
    for length in range(MAX_LENGTH + 1):
        for factors in product(FACTORS, repeat=length):
            vertices = trajectory(start, factors)
            num = prod(v + 1 for v in vertices)
            den = prod(vertices)
            scale = 2 ** length
            difference = den * scale * (start + 1) - num * (scale * (start - 1) + 1)
            require(difference >= 0, "finite envelope", start, factors)
            all_minimal = all(f == 2 for f in factors)
            require((difference == 0) == all_minimal, "equality at the finite maximum", start, factors)
            counts["paths"] += 1
            counts["finite_maxima_attained"] += all_minimal
            for i, factor in enumerate(factors):
                x, q = vertices[i:i + 2]
                require(num * (start - 1) * x * (q - 1) < den * (start + 1) * (x - 1) * (q + 1),
                        "marked loss", start, factors)
                counts["marked_edges"] += 1
                if factor >= 4:
                    require(num * (start - 1) * (2 * x - 1) < den * (start + 1) * (2 * x - 2),
                            "uniform marked loss", start, factors)
                    counts["marked_edges_at_least_four"] += 1
            if prime_start and all(least_divisor(v) == v for v in vertices):
                counts["all_prime_paths"] += 1
                denom = 2 ** depth * (start - 1) + 1
                require(num * denom < den * 2 ** depth * (start + 1), "prime-path envelope", start, factors)
                if length >= depth:
                    require(any(f >= 4 for f in factors[:depth]), "departure by barrier", start, factors)
                    counts["all_prime_paths_reaching_barrier_depth"] += 1


def seed_row(start):
    depth, blocked = first_barrier(start)
    before = trajectory(start, (2,) * (depth - 1))
    achieved = Fraction(prod(v + 1 for v in before), prod(before))
    short_bound = Fraction(2 ** (depth - 1) * (start + 1), 2 ** (depth - 1) * (start - 1) + 1)
    strict_bound = Fraction(2 ** depth * (start + 1), blocked)
    require(achieved == short_bound < strict_bound < Fraction(start + 1, start - 1),
            "attained short envelope and strict cap", start, before)
    divisor = least_divisor(blocked)
    return dict(start=start, first_composite_depth=depth, prime_prefix=before,
                first_composite=blocked, divisor=divisor, complementary_factor=blocked // divisor,
                achieved_short_maximum=str(achieved), strict_prime_path_bound=str(strict_bound))


def main():
    counts = Counter()
    starts = sorted(set(range(2, 32)) | set(SEEDS))
    for start in starts:
        check_start(start, counts)
    report = dict(census=dict(starts=starts, even_multipliers=FACTORS, lengths=[0, MAX_LENGTH],
                              counts=dict(sorted(counts.items()))),
                  witeg_seeds=[seed_row(start) for start in SEEDS])
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
