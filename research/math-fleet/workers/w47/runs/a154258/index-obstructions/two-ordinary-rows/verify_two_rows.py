"""Verify sharp square-index bounds with two fixed ordinary Fibonacci rows."""
from functools import cache
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json
import sys


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


SMALL_PRIMES = tuple(p for p in range(3, 402) if is_prime(p))


def fibonacci(n):
    values = [0, 1]
    while len(values) <= n:
        values.append(values[-2] + values[-1])
    return values


def admissible(parity, rows, bound):
    f = fibonacci(max(bound, *rows))
    return tuple(sorted({f[s] + f[t] ** 2
                         for s in rows for t in range(2, bound + 1)
                         if (f[s] + f[t]) % 2 != parity and (f[s] % 2 or f[t] % 2)}))


@cache
def split_difference(d):
    assert d > 0
    while d % 2 == 0:
        d //= 2
    primes = []
    for p in SMALL_PRIMES:
        if d % p == 0:
            primes.append(p)
            while d % p == 0:
                d //= p
    return primes, d


def may_cover(points, budget):
    """Allow each unsplit large cofactor to cover the union of all its prime columns."""
    @cache
    def visit(uncovered, used, left):
        if len(uncovered) <= left:
            return True
        if not left:
            return False
        choices = set()
        for a, b in combinations(uncovered[:left + 1], 2):
            small, large = split_difference(b - a)
            for p in small:
                if p not in used:
                    choices.add((p, a % p, True))
            if large > 1:
                choices.add((large, a % large, False))
        for modulus, residue, is_small in sorted(choices):
            if is_small:
                remaining = tuple(x for x in uncovered if x % modulus != residue)
                labels = tuple(sorted((*used, modulus)))
            else:
                remaining = tuple(x for x in uncovered if gcd(x - residue, modulus) == 1)
                labels = used
            if visit(remaining, labels, left - 1):
                return True
        return False

    return visit(points, (), budget)


def check_threshold(row):
    e, k = row["parity"], row["budget"]
    indices, last = row["ordinary_indices"], row["first_square_index"]
    points = admissible(e, indices, last)
    earlier = admissible(e, indices, last - 1)
    assert len(points) == row["shift_count"]
    assert not may_cover(points, k)
    columns = [(int(p), int(r)) for p, r in row["predecessor_cover"]]
    assert len(columns) <= k and len({p for p, r in columns}) == len(columns)
    assert all(is_prime(p) and p != 2 and 0 <= r < p for p, r in columns)
    assert all(any(x % p == r for p, r in columns) for x in earlier)
    m, a = int(row["modulus"]), int(row["progression"])
    product = 2
    for p, r in columns:
        product *= p
        assert a % p == r
    assert m == product and 0 <= a < m and a % 2 == e
    assert [str(x) for x in points if gcd(a - x, m) == 1] == row["new_coprime_shifts"]
    assert row["new_coprime_shifts"]


def check_obstruction(row):
    m, a, e = int(row["m"]), int(row["a"]), row["parity"]
    columns = [(int(p), int(r)) for p, r in row["classes"]]
    product = 2
    for p, r in columns:
        assert is_prime(p) and p % 2 and a % p == r
        product *= p
    assert product == m and a % 2 == e
    f = fibonacci(max(row["rows"]))
    x, y = 0, 1
    for t in range(row["period"]):
        if t:
            assert (x, y) != (0, 1)
        for s in row["rows"]:
            if not (f[s] % 2 or x % 2):
                continue
            residue = (a - f[s] - x*x) % m
            if residue % 2:
                assert gcd(residue, m) > 1 and residue not in {p for p, r in columns}
        x, y = y, (x + y) % m
    assert (x, y) == (0, 1)


if __name__ == "__main__":
    filename = sys.argv[1] if len(sys.argv) > 1 else "two-row-thresholds.json"
    data = json.loads(Path(__file__).with_name(filename).read_text())
    for row in data["thresholds"]:
        check_threshold(row)
        print(row["parity"], row["budget"], row["first_square_index"])
    for row in data["complete_obstructions"]:
        check_obstruction(row)
        print("No prime in either row on", row["a"], "modulo", row["m"])
