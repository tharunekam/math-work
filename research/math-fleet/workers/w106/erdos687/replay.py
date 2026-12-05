"""Evaluate the deferred-singleton search using independent bit-mask arithmetic."""
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
import json


def primes_through(x):
    return tuple(p for p in range(2, x + 1) if all(p % d for d in range(2, isqrt(p) + 1)))


def feasible(moduli, sites, budget=0):
    sites = tuple(sorted(set(sites)))
    row_masks = []
    for p in moduli:
        rows = {}
        for i, n in enumerate(sites):
            r = n % p
            rows[r] = rows.get(r, 0) | (1 << i)
        row_masks.append(list(rows.values()))

    @lru_cache(None)
    def visit(i, mask, b):
        n = mask.bit_count()
        if n <= b + len(moduli) - i:
            return True
        capacity = b + sum(max(((mask & row).bit_count() for row in rows), default=0)
                           for rows in row_masks[i:])
        if n > capacity:
            return False
        for row in row_masks[i]:
            if (mask & row).bit_count() >= 2 and visit(i + 1, mask & ~row, b):
                return True
        return visit(i + 1, mask, b + 1)

    verdict = visit(0, (1 << len(sites)) - 1, budget)
    return verdict, visit.cache_info().currsize


def direct(ps, sites, budget):
    return any(sum(all(n % p != r for p, r in zip(ps, rs)) for n in sites) <= budget
               for rs in product(*(range(p) for p in ps)))


if __name__ == "__main__":
    checks = 0
    for ps in [(), (2,), (2, 3), (2, 4, 5), (3, 5, 7)]:
        for size in range(8):
            for sites in combinations(range(7), size):
                for budget in range(3):
                    assert feasible(ps, sites, budget)[0] == direct(ps, sites, budget)
                    checks += 1
    results = []
    for p, boundary in [(23, 39), (29, 45), (31, 57), (37, 65), (41, 73), (43, 89)]:
        for h in (boundary, boundary + 1):
            hit, visited = feasible(primes_through(p), range(1, h + 1))
            results.append(dict(x=p, length=h, covered=hit, states=visited))
            print(json.dumps(results[-1]), flush=True)
    print(json.dumps(dict(exhaustive_controls=checks, results=results)), flush=True)
