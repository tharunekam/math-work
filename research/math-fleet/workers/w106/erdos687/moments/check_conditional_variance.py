"""Independently check the row variance formula against every CRT translation."""
from fractions import Fraction
from math import gcd, prod
from itertools import product
import json


def check(moduli, p, H):
    Q = prod(moduli)
    V = Fraction(prod(q - 1 for q in moduli), Q)
    lengths = [len(range(r, H + 1, p)) for r in range(1, p + 1)]
    def var(L):
        value = Fraction(0)
        for active in product([0, 1], repeat=len(moduli)):
            d = prod(q for q, used in zip(moduli, active) if used)
            t = prod(Fraction(1 if used else q - 2, q)
                     for q, used in zip(moduli, active))
            r = L % d
            value += t * r * (1 - Fraction(r, d))
        return value
    formula = sum(map(var, lengths)) - var(H)/p + V**2 * (
        sum(l*l for l in lengths) - Fraction(H*H, p))
    total = 0
    for b in range(Q):
        counts = [0] * p
        for n in range(1, H + 1):
            if gcd(n+b, Q) == 1:
                counts[n % p] += 1
        total += p * sum(c*c for c in counts) - sum(counts)**2
    direct = Fraction(total, Q*p)
    assert direct == formula
    return dict(Q=Q, p=p, H=H, expected_centered_energy=str(direct))


if __name__ == "__main__":
    print(json.dumps([check([2, 3, 5, 7], p, H)
                      for p, H in [(11, 40), (13, 110), (17, 233)]], indent=2))
