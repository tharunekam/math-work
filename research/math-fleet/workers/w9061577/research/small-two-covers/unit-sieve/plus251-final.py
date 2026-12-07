#!/usr/bin/env python3
"""Independent exhaustive two-prime proof for the final signed-pair fiber."""
from itertools import product
from math import gcd, isqrt

F = (-49583, -671136, 1577340, -3590784, -7969500)
Q = (1, 671136, -78209249220, 8827848705038976, 971470182125728246500)
L, H, M = 49583, 1, 119
ROWS = dict([[673,[[434,443,304,195]]],[757,[[98,408,211,276]]],[919,[[48,84,273,849]]],[1259,[[504,996,273,38]]],[2381,[[735,990,1810,1088],[1154,1114,1911,1578],[1288,479,1077,1425],[1891,1582,1156,643]]],[6427,[[3257,4094,5311,4787],[4321,2220,2122,2071],[4454,6173,5376,2215],[4521,5124,5181,3022]]]])

def field_value(poly, x, p):
    value = 0
    for coefficient in poly:
        value = (value*x + coefficient) % p
    return value


def check_unit_ranks():
    # Every nonzero exponent vector is detected in at least one character.
    for ell in (7, 17):
        dimension = 2
        for vector in product(range(ell), repeat=dimension):
            if not any(vector):
                continue
            detected = False
            for p in ROWS:
                if (p-1) % ell:
                    continue
                for _, u, v, _ in ROWS[p]:
                    base = [u, v]
                    z = 1
                    for b, e in zip(base, vector):
                        z = z * pow(b, e, p) % p
                    if pow(z, (p-1)//ell, p) != 1:
                        detected = True
            assert detected, (ell, vector)


def images(p):
    rows = ROWS[p]
    exponent = (p-1)//gcd(M, p-1)
    inverses = [pow(alpha, -1, p) for r, u, v, alpha in rows]
    points = 0
    allowed = set()
    a, b, c, d, e = F
    for t in range(p):
        bt, ct, dt, et = b*t % p, c*t**2 % p, d*t**3 % p, e*t**4 % p
        for s in range(p):
            value = ((((a*s+bt)*s+ct)*s+dt)*s+et) % p
            if value != H % p:
                continue
            point = tuple((L*s-r*t)*inverse % p
                          for (r, u, v, alpha), inverse in zip(rows, inverses))
            assert all(point)
            allowed.add(tuple(pow(x, exponent, p) for x in point))
            points += 1
    return points, allowed



def main():
    assert all(Q[k]*L**(4-k) == -L**3*F[k] for k in range(5))
    for p, rows in ROWS.items():
        assert p > 2 and all(p % q for q in range(2, isqrt(p)+1))
        for r, u, v, alpha in rows:
            assert field_value(Q, r, p) == 0
            assert min(u, v, alpha) > 0 and max(u, v, alpha) < p
    check_unit_ranks()
    both = set(product(range(M), repeat=2))
    expected = {2381: [[13,32],[18,63],[48,25],[89,28],[108,69],[110,17],[112,60]], 6427: [[1,114],[3,66],[55,83],[55,104],[62,29],[63,19],[64,58],[84,53],[90,19],[92,115],[94,7],[101,71],[102,77],[105,20],[108,105],[110,16],[117,21]]}
    for p, count, size in [(2381, 2360, 590), (6427, 6416, 3204)]:
        points, patterns = images(p)
        assert (points, len(patterns)) == (count, size)
        k = (p-1)//M
        assert k % 2 == 0
        pairs = {(a,b) for a,b in product(range(M), repeat=2)
                 if tuple(pow(pow(u,a,p)*pow(v,b,p),k,p)
                          for r,u,v,alpha in ROWS[p]) in patterns}
        assert sorted(pairs) == list(map(tuple, expected[p]))
        both &= pairs
        print(p, points, len(patterns), sorted(pairs), len(both))
    assert not both
    print("The two sets of exponent pairs are disjoint.")


if __name__ == "__main__":
    main()
