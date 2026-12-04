"""Screen specified periods with residue-independent inequalities. No cover search."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from itertools import product
import json
from math import lcm, prod
import sys

import numpy as np
from sympy import factorint, isprime


PERIODS = [55_440, 110_880, 166_320, 720_720, 1_441_440, 24_504_480,
           73_513_440, 232_792_560, 26_771_144_400, 321_253_732_800]


def prime_powers(n):
    return {int(q): int(q) ** int(k) for q, k in factorint(n).items()}


def shifted_prime_pool(period):
    ranges = [[int(q) ** k for k in range(int(e) + 1)] for q, e in factorint(period).items()]
    ds = (prod(factors) for factors in product(*ranges))
    return sorted(d for d in ds if d >= 4 and d % 2 == 0 and isprime(d + 1))


def delete_sparse_digits(pool):
    remaining = list(pool)
    deleted = []
    while remaining:
        powers = prime_powers(lcm(*remaining))
        for q, power in powers.items():
            group = [d for d in remaining if d % power == 0]
            if len(group) < q:
                deleted.append({"prime": q, "power": power, "count": len(group)})
                remaining = [d for d in remaining if d % power]
                break
        else:
            break
    return remaining, deleted


def moment_coefficients(pool):
    """Group rational summands that use the same product of distortion factors."""
    base = lcm(*pool)
    primes = sorted(prime_powers(base))
    index = {q: i for i, q in enumerate(primes)}
    scale = base * base
    powers = {d: prime_powers(d) for d in pool}
    groups = defaultdict(list)
    for d, factors in powers.items():
        q = max(factors)
        power = factors[q]
        others = tuple(index[r] for r in factors if r != q)
        groups[q].append((d // power, power, others))

    coefficients = []
    for q in primes:
        first, second = Counter(), Counter()
        items = groups[q]
        for i, (m, power, mask) in enumerate(items):
            first[mask] += scale // (m * power)
            for j in range(i + 1):
                n, other, extra = items[j]
                merged = tuple(sorted(set(mask) | set(extra)))
                denominator = lcm(m, n) * power * other
                second[merged] += (1 if i == j else 2) * (scale // denominator)
        coefficients.extend([first, second])
    masks = sorted(set().union(*coefficients))
    matrix = [[row[m] for m in masks] for row in coefficients]
    return primes, masks, matrix, scale


def choose_deltas(masks, matrix, scale, n):
    """Optimize a one-sided bound, then use exact rationals for all verdicts."""
    numeric = np.array([[v / scale for v in row] for row in matrix])
    powers = np.array([[int(j in mask) for j in range(n)] for mask in masks])

    def objective(grid):
        delta = np.array(grid) / 40
        weights = np.exp(powers @ (-np.log1p(-delta)))
        first, second = (numeric @ weights).reshape((-1, 2)).T
        factors = 4 * delta * (1 - delta)
        alternate = np.divide(second, factors, out=np.full_like(second, np.inf), where=factors > 0)
        return np.minimum(first, alternate).sum()

    best = None
    for start in (0, 8, 16):
        grid = [start] * n
        for _ in range(4):
            old = grid.copy()
            for j in range(n):
                def loss(v):
                    trial = grid.copy()
                    trial[j] = v
                    return objective(trial)
                grid[j] = min(range(21), key=loss)
            if grid == old:
                break
        if best is None or objective(grid) < best[0]:
            best = (objective(grid), grid)
    return [Fraction(i, 40) for i in best[1]]


def exact_eta(pool):
    primes, masks, matrix, scale = moment_coefficients(pool)
    delta = choose_deltas(masks, matrix, scale, len(primes))
    weights = [prod(1 / (1 - delta[j]) for j in mask) for mask in masks]
    values = [sum(Fraction(c, scale) * w for c, w in zip(row, weights)) for row in matrix]
    total = Fraction(0)
    for i, d in enumerate(delta):
        first, second = values[2 * i : 2 * i + 2]
        total += min(first, second / (4 * d * (1 - d))) if d else first
    return {"eta": str(total), "eta_approx": float(total),
            "delta": {str(q): str(d) for q, d in zip(primes, delta)}}


def profile(period):
    pool = shifted_prime_pool(period)
    core, deletions = delete_sparse_digits(pool)
    halves = [d // 2 for d in core]
    direct, pair = exact_eta(core), exact_eta(halves)
    return {"period": period, "input_pool_size": len(pool), "core_pool_size": len(core),
            "core_lcm": reduce(lcm, core, 1), "deletions": deletions,
            "core_reciprocal_sum": str(sum(Fraction(1, d) for d in core)),
            "raw_one_hot_variables": sum(core), "direct": direct, "half_pool": pair,
            "excluded_direct": Fraction(direct["eta"]) < 1,
            "excluded_pair": Fraction(pair["eta"]) < 2}


if __name__ == "__main__":
    if sys.argv[1:] == ["--range-2003"]:
        pool = [p - 1 for p in range(5, 2004) if isprime(p)]
        core, steps = delete_sparse_digits(pool)
        result = {"max_prime": 2003, "input_pool_size": len(pool), "core_pool_size": len(core),
                  "deletions": steps, "core_moduli": core, "direct": exact_eta(core)}
    elif not sys.argv[1:]:
        result = [profile(period) for period in PERIODS]
    else:
        raise SystemExit("Usage: profile_periods.py [--range-2003]")
    print(json.dumps(result, indent=2))
