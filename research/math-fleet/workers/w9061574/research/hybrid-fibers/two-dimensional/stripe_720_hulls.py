"""Verify all-prime, single-extra-divisor obstructions for the 260-phase 720 stripe."""
import json
from math import gcd, lcm
from pathlib import Path

from stripe_720_density import active_rays, uncovered_area


def bezout(a, b):
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    g, s, t = bezout(b, a % b)
    return g, t, s - (a // b)*t


def lattice(points, period):
    # Columns (B,0), (C,D) span differences and both coordinate periods.
    B, C, D = period, 0, period
    u0, v0 = points[0]
    for u, v in points[1:]:
        x, y = u-u0, v-v0
        d, s, t = bezout(D, y)
        b = gcd(B, (y*C - D*x)//d)
        C, D, B = (s*C + t*x) % b, d, b
    return [B, C, D], [(u0-C*(v0//D)) % B, v0 % D]


def normalized(d, a, b, c):
    g = gcd(d, gcd(a, b))
    assert c % g == 0
    n = d//g
    return n, a//g % n, b//g % n, c//g % n


def audit():
    here = Path(__file__).resolve().parent
    data = json.loads((here / "stripe-720-hulls.json").read_text())
    source = json.loads((here / "stripe-720-density.json").read_text())
    rows = source["rows"]
    recorded = {(case["k"], case["l"]) for case in data["cases"]}
    expected = set()
    horizontal = (555, 1131, 1419, 1995, 2859, 3435, 4011, 4299)
    for k in horizontal:
        for l in range(0, 4320, 720):
            if uncovered_area(active_rays(rows, k, l)):
                expected.add((k, l))
    assert recorded == expected and len(recorded) == len(data["cases"]) == 27
    checked = {}
    for case in data["cases"]:
        rays = active_rays(rows, case["k"], case["l"])
        period = lcm(*(r[0] for r in rays))
        assert period == case["period"]
        points = case["witnesses"]
        for u, v in points:
            assert 0 <= u < period and 0 <= v < period
            assert all((a*u+b*v-c) % d != 0 for d, a, b, c in rays)
        basis, residue = lattice(points, period)
        assert basis == case["basis"] and residue == case["residue"]
        B, C, D = basis
        x, y = residue
        # The witnesses span this coset. Every surviving point lies in it:
        # both membership congruences cover the complete survivor set.
        vertical = normalized(D, 0, 1, y)
        oblique = normalized(B*D, D, -C, D*x-C*y)
        assert uncovered_area(rays + [vertical]) == 0
        assert uncovered_area(rays + [oblique]) == 0
        key = ",".join(map(str, basis))
        if key not in checked:
            value = gcd((1 << (4320*B))-1, (1 << (4320*C))*3**(4320*D)-1)
            assert str(value) == data["gcd"][key]
            rem = value
            for p, *_ in rows:
                while rem % p == 0:
                    rem //= p
            assert rem == 1
            checked[key] = value
    assert set(checked) == set(data["gcd"])
    print(len(recorded), "surviving coarse cells;", len(checked), "different lattice bases")
    print(sum(len(c["witnesses"]) for c in data["cases"]), "independently tested uncovered witnesses")
    print("Every prime divisor of all eight necessary gcds divides the existing CRT modulus.")


if __name__ == "__main__":
    audit()
