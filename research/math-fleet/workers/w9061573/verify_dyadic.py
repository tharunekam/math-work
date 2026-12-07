"""Exact checks for dyadic_footprint.md. Run with Python 3."""
from fractions import Fraction
from itertools import product
from math import gcd, lcm


def rho(q):
    ans = Fraction(1)
    for prime in range(2, q + 1):
        exponent = 0
        while q % prime == 0:
            exponent += 1
            q //= prime
        if exponent:
            ans *= 1 + exponent * Fraction(prime - 1, prime)
        if q == 1:
            break
    return ans


def finite_tests():
    families = cases = 0
    for lower in range(1, 5):
        moduli = list(range(lower, 2 * lower))
        period = lcm(*moduli)
        whole = (1 << period) - 1
        event = {(q, a): sum(1 << x for x in range(a, period, q))
                 for q in moduli for a in range(q)}
        masks = {0, whole, sum(1 << x for x in range(1, period, 2)),
                 sum(1 << x for x in range(period) if x * x % 11 < 4)}
        for q in moduli:
            raw_row = sum(Fraction(gcd(q, r), r) for r in moduli)
            assert raw_row <= rho(q)
        for phases in product(*(range(-1, q) for q in moduli)):
            chosen = [(q, a) for q, a in zip(moduli, phases) if a >= 0]
            cells = [event[pair] for pair in chosen]
            union = 0
            for cell in cells:
                union |= cell
            rows = [
                sum(Fraction(gcd(q, r), r) for r, b in chosen if (a - b) % gcd(q, r) == 0)
                for q, a in chosen
            ]
            for (q, _), cell, row in zip(chosen, cells, rows):
                assert row == Fraction(q * sum((cell & c).bit_count() for c in cells), period)
            for mask in masks:
                increment = Fraction((mask & union).bit_count(), period)
                local = [Fraction(q * (cell & mask).bit_count(), period)
                         for (q, _), cell in zip(chosen, cells)]
                sharp = sum(s * s / (q * row) for s, (q, _), row in zip(local, chosen, rows))
                divisor = sum(s * s / (q * rho(q)) for s, (q, _) in zip(local, chosen))
                assert divisor <= sharp <= increment
                cases += 1
            families += 1
    return families, cases


if __name__ == "__main__":
    families, cases = finite_tests()
    print(f"{families} singleton families; {cases} exact masked union inequalities")
