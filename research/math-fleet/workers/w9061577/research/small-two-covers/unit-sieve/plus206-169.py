#!/usr/bin/env python3
"""Independent finite character proof, using all affine pairs and modular powers."""
from itertools import product
from math import gcd, isqrt

F = (-9335, -232084, 190896, -137224, -527636)
Q = (1, 232084, -1782014160, 11958004683400, 429217465905983500)
L, H, M = 9335, 169, 72
# [theta, U1, U2, alpha] under degree-one embeddings from the native exporter.
ROWS = dict([[211,[[33,14,96,2]]],[223,[[21,10,118,109],[68,150,148,45]]],[433,[[337,75,57,132],[417,251,342,47]]],[1033,[[268,805,833,154],[518,788,957,800],[805,773,935,910],[816,280,664,99]]],[1093,[[13,78,592,155],[217,1051,936,56],[630,858,490,543],[958,662,812,265]]]])


def field_value(poly, x, p):
    value = 0
    for coefficient in poly:
        value = (value*x + coefficient) % p
    return value


def check_unit_ranks():
    # Every nonzero exponent vector is detected in at least one character.
    for ell in (2, 3):
        dimension = 3 if ell == 2 else 2
        for vector in product(range(ell), repeat=dimension):
            if not any(vector):
                continue
            detected = False
            for p in (211, 223):
                if (p-1) % ell:
                    continue
                for _, u, v, _ in ROWS[p]:
                    base = [-1, u, v] if ell == 2 else [u, v]
                    z = 1
                    for b, e in zip(base, vector):
                        z = z * pow(b, e, p) % p
                    if pow(z, (p-1)//ell, p) != 1:
                        detected = True
            assert detected, (ell, vector)


def images(p):
    rows = ROWS[p]
    exponent = (p-1)//gcd(M, p-1)
    points = 0
    allowed = set()
    a, b, c, d, e = F
    for t in range(p):
        bt, ct, dt, et = b*t % p, c*t**2 % p, d*t**3 % p, e*t**4 % p
        for s in range(p):
            value = ((((a*s+bt)*s+ct)*s+dt)*s+et) % p
            if value != H % p:
                continue
            point = tuple((L*s-r*t)*pow(alpha, -1, p) % p
                          for r, u, v, alpha in rows)
            assert all(point)
            allowed.add(tuple(pow(x, exponent, p) for x in point))
            points += 1
    return points, allowed


def predicted(p, sign, i, j):
    exponent = (p-1)//gcd(M, p-1)
    return tuple(pow((-1)**sign*pow(u, i, p)*pow(v, j, p), exponent, p)
                 for _, u, v, _ in ROWS[p])


def main():
    for p, rows in ROWS.items():
        assert p > 2 and all(p % q for q in range(2, isqrt(p)+1))
        for r, u, v, alpha in rows:
            assert field_value(Q, r, p) == 0
            assert min(u, v, alpha) > 0 and max(u, v, alpha) < p
    assert all(Q[k]*L**(4-k) == -L**3*F[k] for k in range(5))
    check_unit_ranks()
    candidates = list(product(range(2), range(M), range(M)))
    assert len(candidates) == 10368
    for p, count, remaining in [(433, 448, 456), (1033, 996, 36), (1093, 1064, 0)]:
        points, allowed = images(p)
        candidates = [x for x in candidates if predicted(p, *x) in allowed]
        assert (points, len(candidates)) == (count, remaining)
        print(p, points, len(allowed), len(candidates))
    print("All global unit exponent classes eliminated.")


if __name__ == "__main__":
    main()
