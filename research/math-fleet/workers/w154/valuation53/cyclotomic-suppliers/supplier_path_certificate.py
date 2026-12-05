"""Exclude missing ordinary supplier vertices by an exact dyadic path bound."""

from functools import cache
from itertools import product
from math import isqrt


def small_primes(limit):
    prime = bytearray(b'\x01') * (limit + 1)
    prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            for multiple in range(p * p, limit + 1, p):
                prime[multiple] = 0
    return [p for p in range(3, limit + 1, 2) if prime[p]]


def check_missing(rank, *, horizon=34, period=1260, residue=1259, prime_limit=14000,
                  lower_bound=None):
    """Check a missing vertex, or all forests in a class when rank is None."""
    n = horizon
    scale = 3 << (n + 2)
    assert rank is None or 1 <= rank <= n
    assert 0 <= residue < period
    least = residue if lower_bound is None else lower_bound
    assert least >= 209 and 4**least > prime_limit and 2*least+1 > 53
    assert 4**least > 3 * scale and 4**least > 2**(n + 2)
    primes = small_primes(prime_limit)
    moduli = [(p, pow(4, residue, p)) for p in primes if pow(4, period, p) == 1]
    exponent_divisors = [p for p in primes if period % p == 0 and p <= 53]
    offsets = {1: 1, 2: 3}
    omitted = None if rank is None else (rank, offsets[rank] if rank <= 2 else (1 << (rank-2))-1)

    def weight(k):
        assert k <= n + 2
        return scale >> k

    @cache
    def permitted(k, b):
        if (k, b) == omitted:
            return False
        return all(((1 << k) * x - b) % p for p, x in moduli)

    def terminal(k):
        return (k % 2 == 1 and permitted(k, 1) and
                all((2 * residue + k) % p for p in exponent_divisors))

    @cache
    def path_tail(k, b, first_rank):
        """Upper bound for the entire unselected continuation of one path."""
        jump = max(1, first_rank - k)
        if jump % 2 == 0:
            jump += 1
        while k + jump <= n and not permitted(k + jump, (b << jump) + 1):
            jump += 2
        return 2 * weight(k + jump)

    after = n + 1 if n % 2 == 0 else n + 2
    remaining_terminals = [0] * (n + 2)
    remaining_terminals[n + 1] = (8 * scale) // (3 << after)
    assert (8 * scale) % (3 << after) == 0
    for k in range(n, 0, -1):
        remaining_terminals[k] = remaining_terminals[k + 1]
        if terminal(k):
            remaining_terminals[k] += weight(k) + path_tail(k, 1, k + 1)

    visited = pruned_upper = pruned_product = unresolved = 0

    def visit(k, endpoints, used):
        nonlocal visited, pruned_upper, pruned_product, unresolved
        if unresolved:
            return
        visited += 1
        if used >= scale:
            pruned_product += 1
            return
        upper = used + remaining_terminals[k]
        upper += sum(path_tail(j, b, k) for j, b in endpoints)
        if upper < scale:
            pruned_upper += 1
            return
        if k > n:
            unresolved += 1
            return

        # At most one incoming vertex on each selected path at this rank.
        choices = []
        for index, (previous, b) in enumerate(endpoints):
            jump = k - previous
            candidate = (b << jump) + 1
            if jump % 2 == 1 and permitted(k, candidate):
                choices.append((index, candidate))
        if terminal(k):
            choices.append((len(endpoints), 1))
        for mask in product((False, True), repeat=len(choices)):
            chosen = [v for v, take in zip(choices, mask) if take]
            if len({b for _, b in chosen}) < len(chosen):
                continue
            next_endpoints = list(endpoints)
            for index, b in chosen:
                if index == len(endpoints):
                    next_endpoints.append((k, b))
                else:
                    next_endpoints[index] = (k, b)
            visit(k + 1, tuple(next_endpoints), used + len(chosen) * weight(k))

    visit(1, (), 0)
    return {"rank": rank, "visited": visited, "product": pruned_product,
            "upper": pruned_upper, "unresolved": unresolved}


if __name__ == "__main__":
    import json
    import sys

    sys.setrecursionlimit(5000)
    rows = [check_missing(j) for j in range(13, 31)]
    parity = []
    for b in range(2, 9):
        rank = (1 << (b + 2)) + 1
        period = 315 << b
        row = check_missing(rank, horizon=rank + 9, period=period, residue=period - 1)
        parity.append({"b": b, "period": period, "horizon": rank + 9, **row})
    assert all(row["unresolved"] == 0 for row in rows + parity)
    print(json.dumps({"consecutive": rows, "two_adic": parity}, indent=2))
