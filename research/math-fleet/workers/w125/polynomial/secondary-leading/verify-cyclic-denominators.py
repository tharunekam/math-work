"""Certify the square-denominator cyclic-difference classification for widths 1..200.

Uses the two W125 independently verified complete factorizations of 10^w-1.
Every fraction is tested by both a forward bit walk and a reversed explicit graph walk.
"""
import json
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def order(modulus, bound):
    if modulus == 1:
        return 1
    value = 1
    for step in range(1, bound + 1):
        value = 10 * value % modulus
        if value == 1:
            return step
    raise AssertionError("order bound")


def bit_walk(num, den, width):
    remainder = num
    edges = []
    for _ in range(width):
        digit, remainder = divmod(10 * remainder, den)
        edges.append(digit)
    assert remainder == num
    for start in range(10):
        reachable = 1 << start
        for edge in edges:
            reachable = ((reachable << edge) | (reachable >> edge)) & 1023
            if not reachable:
                break
        if reachable & (1 << start):
            return True
    return False


ADJACENT = [[tuple(t for t in range(10) if abs(t - d) == edge) for d in range(10)]
            for edge in range(10)]


def reverse_walk(num, den, width):
    q = 10**width - 1
    edges = tuple(map(int, str(num * (q // den)).zfill(width)))[::-1]
    for first in range(10):
        @lru_cache(None)
        def closes(position, current):
            if position == width:
                return current == first
            return any(closes(position + 1, target) for target in ADJACENT[edges[position]][current])
        if closes(0, first):
            return True
    return False


def main():
    factors = json.loads((ROOT / "h2-screen/lucas100.json").read_text())["factors"]
    extension = ROOT / "runs/a087597/periods101-200/certificates.json"
    factors.update(json.loads(extension.read_text())["factors"])
    rows = []
    cases = accepted = 0
    for width in range(1, 201):
        primes = {int(p): val for p, val in factors[str(width)].items()}
        product = root = 1
        for prime, val in primes.items():
            product *= prime**val
            root *= prime**(val//2)
        assert product == 10**width-1
        square_primes = [p for p,val in primes.items() if val >= 2]
        support_order = lcm(*(order(p, width) for p in square_primes))
        possible = {}
        for t in range(2, root + 1):
            if root % t:
                continue
            den = t*t
            for num in range(1, den):
                if gcd(num, den) != 1:
                    continue
                cases += 1
                yes = bit_walk(num, den, width)
                assert reverse_walk(num, den, width) == yes
                if yes:
                    accepted += 1
                    possible[den] = possible.get(den, 0) + 1
        rows.append({"width":width, "square_prime_support":square_primes,
                     "support_order":support_order, "possible":possible})
    assert cases == 31182 and accepted == 1810
    assert {den for row in rows for den in row["possible"]} == {9,121,1089}
    assert all((set(row["possible"]) <= {9}) or row["width"] % 22 == 0 for row in rows)
    assert all(not row["possible"] for row in rows if row["width"] % 2)
    print(json.dumps({"fractions_tested":cases, "closed":accepted, "rows":rows}, indent=2))


if __name__ == "__main__":
    main()
