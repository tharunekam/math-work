"""Replay the stored necessary conditions with Python's standard library."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import isqrt, lcm, prod
from pathlib import Path


ROOT = Path(__file__).parent


@lru_cache(maxsize=None)
def factors(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            result[d] = 1 + result.get(d, 0)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        result[n] = 1
    return result


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def replay_deletions(pool, record):
    assert len(pool) == record["input_pool_size"]
    for step in record["deletions"]:
        q, power = step["prime"], step["power"]
        assert prime(q) and list(factors(power)) == [q]
        assert all(d % (power * q) for d in pool)
        drop = [d for d in pool if d % power == 0]
        assert 0 < len(drop) == step["count"] < q
        pool = [d for d in pool if d % power]
    assert len(pool) == record["core_pool_size"]
    return pool


def replay_moments(pool, receipt):
    deltas = {int(p): F(v) for p, v in receipt["delta"].items()}
    assert all(0 <= v <= F(1, 2) for v in deltas.values())

    @lru_cache(maxsize=None)
    def nu(m):
        return prod(1 / (1 - deltas[p]) for p in factors(m))

    groups = defaultdict(list)
    for d in pool:
        factorization = factors(d)
        q = max(factorization)
        assert all(p in deltas for p in factorization)
        groups[q].append((q ** factorization[q], d // (q ** factorization[q])))
    eta = F(0)
    for q, items in groups.items():
        first = sum(F(nu(m), s * m) for s, m in items)
        delta = deltas[q]
        if delta == 0:
            eta += first
            continue
        second = F(0)
        for s, m in items:
            for t, n in items:
                v = lcm(m, n)
                second += F(nu(v), s * t * v)
        eta += min(first, second / (4 * delta * (1 - delta)))
    assert eta == F(receipt["eta"])
    return eta


def divisors(n):
    powers = [[p ** i for i in range(e + 1)] for p, e in factors(n).items()]
    return sorted(prod(row) for row in product(*powers))


def main():
    bound = json.loads((ROOT / "RANGE_2003.json").read_text())
    assert bound["max_prime"] == 2003
    pool = [p - 1 for p in range(5, 2004) if prime(p)]
    core = replay_deletions(pool, bound)
    assert core == bound["core_moduli"]
    assert replay_moments(core, bound["direct"]) < 1
    print("Range p <= 2003 excluded; 302 prime moduli reduced to 84.")
    for row in json.loads((ROOT / "PERIODS.json").read_text()):
        period = row["period"]
        raw = [d for d in divisors(period) if d >= 4 and prime(d + 1)]
        core = replay_deletions(raw, row)
        assert lcm(*core) == row["core_lcm"] and sum(core) == row["raw_one_hot_variables"]
        assert sum(F(1, d) for d in core) == F(row["core_reciprocal_sum"])
        upper = replay_moments(core, row["direct"])
        half_upper = replay_moments([d // 2 for d in core], row["half_pool"])
        assert (upper < 1) == row["excluded_direct"]
        assert (half_upper < 2) == row["excluded_pair"]
        print(period, "excluded" if upper < 1 or half_upper < 2 else "undecided")


if __name__ == "__main__":
    main()
