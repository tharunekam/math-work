"""Lower-bound fresh prime counts via four-point exponent differences."""
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import json

from stripe_720_density import active_rays
from stripe_720_hulls import bezout


def hermite(points):
    x0, y0 = points[0]
    delta = [(u-x0, v-y0) for u, v in points[1:]]
    C, D = 0, 0
    for x, y in delta:
        d, s, t = bezout(D, y)
        C, D = s*C + t*x, d
    assert D > 0
    B = gcd(*(x-C*(y//D) for x, y in delta))
    assert B > 0
    return B, C % B, D


def reduced(B, C, D):
    u, v = (B, 0), (C, D)
    norm = lambda z: z[0]**2 + z[1]**2
    while True:
        if norm(v) < norm(u):
            u, v = v, u
        d = norm(u)
        n = (2*(u[0]*v[0] + u[1]*v[1]) + d)//(2*d)
        if n == 0:
            return u, v
        v = (v[0] - n*u[0], v[1] - n*u[1])


def difference(vector):
    x, y = vector
    return abs(2**(4320*max(x, 0))*3**(4320*max(y, 0))
               - 2**(4320*max(-x, 0))*3**(4320*max(-y, 0)))


def audit():
    here = Path(__file__).resolve().parent
    data = json.loads((here / "stripe-720-prime-pigeonhole.json").read_text())
    rows = json.loads((here / "stripe-720-density.json").read_text())["rows"]
    old = json.loads((here / "stripe-720-hulls.json").read_text())["cases"]
    assert {(z["k"], z["l"]) for z in old} == {(z["k"], z["l"]) for z in data["cases"]}
    assert len(data["cases"]) == 27
    moduli = [2, 3] + [row[0] for row in rows]

    @lru_cache(None)
    def check_basis(basis):
        u, v = reduced(*basis)
        value = gcd(difference(u), difference(v))
        assert value > 0
        for p in moduli:
            while value % p == 0:
                value //= p
        assert value == 1

    total = 0
    for case in data["cases"]:
        rays = active_rays(rows, case["k"], case["l"])
        points = case["points"]
        assert len(set(map(tuple, points))) == len(points)
        assert (len(points)+2)//3 >= data["minimum"]
        for u, v in points:
            assert u >= 0 and v >= 0
            assert all((a*u+b*v-c) % d != 0 for d, a, b, c in rays)
        for quartet in combinations(points, 4):
            check_basis(hermite(quartet))
            total += 1
    assert check_basis.cache_info().currsize == data["distinct_bases"]
    print("Uncovered witness cells", len(data["cases"]), "four-point subsets", total)
    print("Exact difference lattices", check_basis.cache_info().currsize)
    print("Minimum fresh primes needed in every cell", data["minimum"])


if __name__ == "__main__":
    audit()
