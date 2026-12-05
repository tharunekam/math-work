"""Exact Euler-factor bounds for prime support 2,5,r."""
from fractions import Fraction as F
from math import prod


def rectangle(r=None):
    divisors = (3, 5, 7, 11, 13, 17, 19)
    kept = []
    for a in range(1, 10):
        for e in range(5):
            for f in range(4 if r else 1):
                p = 1 + 2**a * 5**e * (r**f if r else 1)
                if p not in (3, 5) and all(p == q or p % q for q in divisors):
                    kept.append(p)
    mass = F(5, 4) * (F(r, r-1) if r else 1)
    tail = mass * (F(1, 2**9) + F(1, 5**5) + (F(1, r**4) if r else 0))
    reciprocal = sum(F(1, p) for p in kept) + tail
    lower = prod(F(p-1, p) for p in kept) * (1-tail)
    return len(kept), reciprocal, lower


def main():
    count, reciprocal, pure = rectangle()
    assert reciprocal < F(201, 1000) and pure > F(813, 1000)
    print("pure count, reciprocal ceiling and product floor in millionths")
    print(count, -(-10**6 * reciprocal // 1), 10**6 * pure // 1)
    print("r, count, product floor in millionths")
    for r in (7, 11, 13, 17):
        count, _, lower = rectangle(r)
        assert lower > F(271, 360)
        print(r, count, 10**6 * lower // 1)
    lower = pure * (1-F(5, 4*18))
    assert lower > F(271, 360)
    print("r>=19", 10**6 * lower // 1)


if __name__ == "__main__":
    main()
