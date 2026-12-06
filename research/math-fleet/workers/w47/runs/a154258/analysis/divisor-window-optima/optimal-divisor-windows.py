"""Exact optimal shifts for avoiding prescribed divisors in each input parity."""

from functools import lru_cache
from math import isqrt, prod


CERTIFICATES = [
    (6, 0, 169, [(3, 2), (5, 3), (7, 4), (17, 9), (29, 27), (31, 7)]),
    (6, 1, 182, [(7, 2), (3, 1), (5, 1), (11, 3), (13, 12), (19, 3)]),
    (7, 0, 449, [(3, 0), (79, 11), (5, 0), (13, 4), (127, 59), (7, 0), (47, 20)]),
    (7, 1, 258, [(3, 2), (5, 0), (17, 12), (7, 4), (19, 3), (29, 6), (103, 28)]),
    (8, 0, 779, [(3, 0), (5, 0), (17, 7), (7, 0), (13, 4), (23, 13), (47, 20), (79, 11)]),
    (8, 1, 546, [(3, 2), (5, 2), (7, 6), (17, 13), (23, 10), (31, 4), (43, 28), (199, 46)]),
    (9, 0, 1177, [(3, 2), (5, 3), (7, 4), (17, 7), (11, 6), (19, 12), (71, 27), (89, 85), (233, 9)]),
    (9, 1, 1428, [(3, 2), (5, 2), (7, 6), (13, 8), (11, 4), (17, 13), (37, 28), (157, 46), (191, 10)]),
    (10, 0, 4245, [(3, 2), (5, 3), (7, 6), (17, 7), (11, 0), (13, 2), (19, 6), (23, 9), (89, 85), (137, 32)]),
    (10, 1, 4012, [(3, 0), (5, 1), (7, 0), (13, 10), (11, 3), (17, 2), (89, 64), (37, 22), (73, 4), (487, 38)]),
    (11, 0, 7923, [(3, 2), (5, 0), (7, 3), (17, 7), (11, 4), (13, 4), (19, 9), (23, 4), (43, 24), (449, 93), (509, 33)]),
    (11, 1, 6934, [(3, 0), (5, 1), (7, 0), (11, 3), (13, 4), (17, 2), (29, 10), (59, 29), (53, 11), (127, 22), (487, 38)]),
]


def is_prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n) + 1))


def eligible_shifts(limit):
    fib = [0, 1]
    while fib[-1] <= limit:
        fib.append(fib[-1] + fib[-2])
    return sorted({a + b * b for a in fib[2:] for b in fib[2:]
                   if a + b * b <= limit and (a % 2 or b % 2)})


def compatible_cover(points, budget):
    """Branch by prime, processing each prime once. Singleton classes are free to use any fresh prime."""
    groups = []
    for prime in range(3, max(points) - min(points) + 1, 2):
        if not is_prime(prime):
            continue
        masks = {}
        for index, h in enumerate(points):
            masks[h % prime] = masks.get(h % prime, 0) | 1 << index
        useful = tuple(mask for mask in masks.values() if mask.bit_count() >= 2)
        if useful:
            groups.append((max(m.bit_count() for m in useful), prime, useful))
    groups.sort(key=lambda g: (-g[0], g[1]))

    @lru_cache(None)
    def search(rest, slots, which):
        if rest.bit_count() <= slots:
            return True
        if not slots or which == len(groups):
            return False
        # Each genuine class can do at most this much better than a singleton.
        gains = [max(0, max((m & rest).bit_count() for m in g[2]) - 1)
                 for g in groups[which:]]
        if sum(sorted(gains, reverse=True)[:slots]) < rest.bit_count() - slots:
            return False
        _, _, options = groups[which]
        for m in options:
            if (rest & m).bit_count() >= 2 and search(rest & ~m, slots - 1, which + 1):
                return True
        return search(rest, slots, which + 1)

    result = search((1 << len(points)) - 1, budget, 0)
    return result, search.cache_info().misses


@lru_cache(None)
def prime_factors(value):
    factors = []
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            factors.append(divisor)
            while value % divisor == 0:
                value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        factors.append(value)
    return tuple(factors)


def factor_cover(residuals, budget):
    """For a fixed input, enumerate each possible prime divisor of one uncovered residual."""
    if sum(prime_factors(v) == (v,) for v in residuals) > budget:
        return None
    @lru_cache(None)
    def search(rest, slots):
        if not rest:
            return ()
        if slots == 0:
            return None
        item = min(rest, key=lambda v: len(prime_factors(v)))
        for p in prime_factors(item):
            answer = search(tuple(v for v in rest if v % p), slots - 1)
            if answer is not None:
                return (p,) + answer
        return None

    return search(tuple(residuals), budget)


def crt(classes):
    total = prod(p for p, _ in classes)
    return sum(a * (total // p) * pow(total // p, -1, p) for p, a in classes) % total, total


def main():
    for count, parity, bound, lower in CERTIFICATES:
        points = [h for h in eligible_shifts(bound) if h % 2 != parity]
        assert len(lower) == count and len(set(p for p, _ in lower)) == count
        assert all(is_prime(p) and p > 2 and 0 <= r < p for p, r in lower)
        assert points[-1] == bound
        assert all(any(h % p == r for p, r in lower) for h in points if h < bound)
        assert all(bound % p != r for p, r in lower)
        cls, modulus = crt([(2, parity)] + lower)
        assert cls % 2 == parity and all(cls % p == r for p, r in lower)
        covered, nodes = compatible_cover(points, count)
        assert not covered
        last_failure = None
        exceptions = []
        for n in range(parity, bound + 3, 2):
            residuals = [n - h for h in points if h + 3 <= n]
            obstruction = factor_cover(residuals, count)
            if obstruction is not None:
                assert all(any(v % q == 0 for q in obstruction) for v in residuals)
                last_failure = (n, obstruction)
            else:
                exceptions.append(n)
        assert last_failure is not None
        print("divisors", count, "input_parity", parity, "minimal_shift_bound", bound,
              "points", len(points), "universal_check_nodes", nodes,
              "last_finite_failure", last_failure, "initial_successes",
              [n for n in exceptions if n < last_failure[0]],
              "infinite_lower_obstruction", [cls, modulus], flush=True)


if __name__ == "__main__":
    main()
