"""Exact finite certificate for 4 phi(m) = 3m+1 on support {2,17,r}, r != 5."""
from fractions import Fraction
from itertools import product
from math import isqrt, prod

F = Fraction
CUT = 1_000_000
EPS = F(1, 100_000)
GOAL = F(3, 4)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def tail(r, prefix):
    mass = F(17 * r, 16 * (r - 1))
    q = 2
    while q <= CUT:
        v = q
        while v <= CUT:
            d = v
            while d <= CUT:
                p = d + 1
                if p in prefix or p in {3, 17, r} or not prime(p):
                    mass -= F(1, d)
                d *= r
            v *= 17
        q *= 2
    return mass


def survivors(r, prefix):
    rest = tail(r, prefix)
    rows = []
    for flags in product([False, True], repeat=len(prefix)):
        upper = prod((F(p - 1, p) for p, use in zip(prefix, flags) if use), start=F(1))
        lower = upper * (1 - rest)
        if upper > GOAL and lower <= GOAL + EPS:
            rows.append(tuple(p for p, use in zip(prefix, flags) if use))
    print("r", r, "tail <=", rest, "surviving subsets", rows)
    return rows


def main():
    limit = 25_000
    phi = list(range(limit + 1))
    for p in range(2, limit + 1):
        if phi[p] == p:
            for m in range(p, limit + 1, p):
                phi[m] -= phi[m] // p
    small = [(m, 3*m+1) for m in range(1, limit + 1) if 4*phi[m] == 3*m+1]
    assert small == [(1, 4), (5, 16), (85, 256), (21845, 65536)]
    print("small", small)

    pure = F(17, 16)
    for a in range(1, 8):
        for b in range(3):
            d = 2**a * 17**b
            if d+1 in {3, 5, 17} or not prime(d+1):
                pure -= F(1, d)
    assert pure == F(587, 36992)
    uniform_lower = F(4, 5) * (1 - pure - F(17, 16*28))
    assert uniform_lower > GOAL + EPS
    print("r >= 29 lower bound", uniform_lower)

    prefix = (5, 29, 113, 137)
    assert survivors(7, prefix) == [prefix]
    assert survivors(11, (5, 23, 89, 137, 257, 353)) == []
    for r in (13, 19, 23):
        assert survivors(r, (5,)) == []

    # Verify every primitive-root/discrete-log entry used in the manuscript.
    log_table = [(5, 2, (1, 1, 1)), (29, 2, (1, 21, 12)),
                 (113, 3, (12, 5, 8)), (137, 3, (10, 38, 42))]
    for p, g, logs in log_table:
        assert len({pow(g, k, p) for k in range(p-1)}) == p-1
        assert tuple(pow(g, e, p) for e in logs) == tuple(x % p for x in (2, 17, 7))
    print("all exact checks passed")


if __name__ == "__main__":
    main()
