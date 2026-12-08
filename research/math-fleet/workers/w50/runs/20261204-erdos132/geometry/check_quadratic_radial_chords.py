"""Classify exact spoke/chord coincidences at irrational square roots of rational integers.

The field-trace argument bounds phi(m) by 12 and phi(n) by 24. A resultant
quickly excludes most pairs of primitive orders, then reduction modulo Phi_L
checks the positive physical square root separately for every remaining angle.
"""
import json
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path

import sympy as sy

X, Y = sy.symbols("X Y")
# k, discriminant D, positive multiplier c with sqrt(k) = c * sqrt(D)
RADII = [(2, 8, sy.Rational(1, 2)), (3, 12, sy.Rational(1, 2)),
         (5, 5, sy.Integer(1)), (6, 24, sy.Rational(1, 2)),
         (7, 28, sy.Rational(1, 2)), (8, 8, sy.Integer(1))]


@lru_cache(None)
def trace_polynomial(n):
    relation = sy.resultant(sy.cyclotomic_poly(n, X), X**2 - Y*X + 1, X)
    return sy.Poly(relation, Y, domain=sy.QQ).sqf_part().monic()


def primitive_indices(n):
    return [i for i in range(n//2 + 1) if gcd(i, n) == 1]


def trace(n, j, order):
    power = j*(order//n)
    return X**(power % order) + X**((-power) % order)


def coincidences(k, disc, scale, m, n):
    order = lcm(disc, m, n)
    phi = sy.Poly(sy.cyclotomic_poly(order, X), X, domain=sy.QQ)
    gauss = sum(sy.kronecker_symbol(disc, a)*X**(a*(order//disc))
                for a in range(disc)) * scale
    root = sy.Poly(gauss, X, domain=sy.QQ).rem(phi)
    assert (root*root-k).rem(phi).is_zero
    chord = {sy.Poly(trace(n, i, order), X, domain=sy.QQ).rem(phi).as_expr(): i
             for i in primitive_indices(n)}
    result = []
    for j in primitive_indices(m):
        a = sy.Poly(trace(m, j, order), X, domain=sy.QQ)
        b = (root*a + (1-k)).rem(phi).as_expr()
        if b in chord:
            result.append([k, m, j, n, chord[b]])
    return result


def main():
    # phi(n) >= sqrt(n/2), since the factor for 2 is at worst 1/sqrt(2)
    # and p^(a/2-1)(p-1) >= 1 at each odd prime power p^a.
    first = [i for i in range(1, 289) if sy.totient(i) <= 12]
    second = [i for i in range(2, 1153) if sy.totient(i) <= 24]
    records = []
    candidates = 0
    pairs = 0
    for k, disc, scale in RADII:
        for m in first:
            A = int(sy.totient(m))
            if A > max(4, (4+2*int(sy.sqrt(k*disc)))//(k-1)):
                continue
            eliminate = sy.resultant(trace_polynomial(m).as_expr().subs(Y, X),
                                     (Y+k-1)**2 - k*X**2, X)
            eliminate = sy.Poly(eliminate, Y, domain=sy.QQ)
            for n in second:
                B = int(sy.totient(n))
                if B > max(4, 2*A) or A > max(4, 2*B):
                    continue
                pairs += 1
                if eliminate.rem(trace_polynomial(n)).is_zero:
                    candidates += 1
                    records.extend(coincidences(k, disc, scale, m, n))
    report = {"method": "monic trace resultants; primitive positive Gauss sum; exact cyclotomic remainders",
              "phi_m_bound": 12, "phi_n_bound": 24, "order_pairs_examined": pairs,
              "order_pairs_surviving_resultant": candidates,
              "columns": ["squared_radius", "spoke_order", "spoke_exponent_up_to_sign",
                          "positive_chord_order", "chord_exponent_up_to_sign"],
              "positive_matches": records}
    print(json.dumps(report, indent=2))
    Path(__file__).with_name("quadratic-radial-chords.json").write_text(
        json.dumps(report, indent=2)+"\n")


if __name__ == "__main__":
    main()
