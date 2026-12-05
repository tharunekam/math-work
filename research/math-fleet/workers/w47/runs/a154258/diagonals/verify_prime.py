"""Verify an A154258 witness for the initial term of a published progression."""
import argparse
from functools import lru_cache
import json
from math import gcd, isqrt, prod
from pathlib import Path


def ec_add(n, a, p, q):
    # Every inverted denominator must be a unit modulo n. Thus each operation
    # reduces to the elliptic curve group law at every prime divisor of n.
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    u, v = q
    if x == u:
        if (y + v) % n == 0:
            return None
        assert y == v
        slope = (3 * x * x + a) * pow(2 * y, -1, n) % n
    else:
        slope = (v - y) * pow(u - x, -1, n) % n
    w = (slope * slope - x - u) % n
    return w, (slope * (x - w) - y) % n


def ec_mul(n, a, k, point):
    result = None
    while k:
        if k & 1:
            result = ec_add(n, a, result, point)
        k //= 2
        if k:
            point = ec_add(n, a, point, point)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=["gao", "wang"], nargs="?", default="gao")
    case = parser.parse_args().case
    filename = "gao-pratt.json" if case == "gao" else "wang-elliptic.json"
    packet = json.loads(Path(__file__).with_name(filename).read_text())
    nodes = packet["nodes"]
    visited = set()

    @lru_cache(None)
    def verify(p):
        assert p >= 2
        visited.add(str(p))
        row = nodes[str(p)]
        if row.get("trial"):
            assert p <= 100000 and all(p % d != 0 for d in range(2, isqrt(p) + 1))
            return
        if "curve" in row:
            a, b, x, y = row["curve"]
            q = row["q"]
            assert 2 <= q < p
            verify(q)
            assert q > (isqrt(isqrt(p)) + 2) ** 2
            assert gcd(6 * (4 * a ** 3 + 27 * b ** 2), p) == 1
            assert 0 <= x < p and 0 <= y < p
            assert (y * y - x ** 3 - a * x - b) % p == 0
            assert ec_mul(p, a, q, (x, y)) is None
            return
        factors = row["factors"]
        assert len({q for q, _, _ in factors}) == len(factors)
        assert prod(q ** e for q, e, _ in factors) == p - 1
        for q, e, a in factors:
            assert 2 <= q < p and e >= 1 and 1 < a < p
            verify(q)
            assert pow(a, p - 1, p) == 1
            assert gcd(pow(a, (p - 1) // q, p) - 1, p) == 1

    if case == "gao":
        n = 155398989363933186474726425105344056488153156387
        expected_indices = (2, 4)
    else:
        n = int("3939763412672581121898182599728603280412336895559113342123449529012811"
                "376139243610743695185350000191300835935299152713")
        expected_indices = (11, 11)
    s, t = packet["s"], packet["t"]
    assert packet["n"] == n and (s, t) == expected_indices
    fib = [0, 1]
    while len(fib) <= max(s, t):
        fib.append(fib[-1] + fib[-2])
    assert (fib[s] % 2 or fib[t] % 2) and packet["p"] % 2 == 1
    assert packet["p"] + fib[s] + fib[t] ** 2 == n
    verify(packet["p"])
    assert visited == nodes.keys()
    print(f"Verified {len(nodes)} primality nodes; n = {packet['p']} + F_{s} + F_{t}^2.")


if __name__ == "__main__":
    main()
