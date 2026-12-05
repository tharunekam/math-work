"""Exact interval certificate for N=4*phi(m)=3*m+1 with 257 | N."""
from fractions import Fraction as Q
from math import isqrt, prod

F = 257
SCALE = 10**14
CUTOFF = 8192


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def ceil(x):
    return -(-x.numerator // x.denominator)


def grid(r):
    # r=1 has f=0 only. The exterior is covered by its three geometric strips.
    z = Q(0) if r == 1 else Q(1, r)
    outside = Q(F, F - 1) / (1 - z) * (Q(1, 2**16) + Q(1, F**4) + z**6)
    tail = ceil(SCALE * outside)
    small = []
    divisors = [q for q in range(2, 98) if prime(q)]
    for a in range(1, 17):
        for e in range(4):
            for f in range(1 if r == 1 else 6):
                p = 1 + 2**a * F**e * r**f
                if p in (3, F, r) or any(p != q and p % q == 0 for q in divisors):
                    continue
                if p <= CUTOFF:
                    small.append(p)
                else:
                    tail += (SCALE + p - 1) // p
    return sorted(small), tail


def exclusion(r):
    small, tail = grid(r)
    remaining = [0] * (len(small) + 1)
    remaining[-1] = tail
    for j in range(len(small)-1, -1, -1):
        remaining[j] = remaining[j+1] + (SCALE + small[j] - 1) // small[j]
    minimum = (8*F*r + 1) // 3  # ceil((8*F*r-1)/3)
    nodes = 0
    deepest = 0

    def visit(j, numerator, denominator):
        nonlocal nodes, deepest
        nodes += 1
        deepest = max(deepest, j)
        if 4*numerator <= 3*denominator:
            return True
        if 4*minimum*numerator*(SCALE-remaining[j]) > (3*minimum+1)*denominator*SCALE:
            return True
        if j == len(small):
            return False
        p = small[j]
        return (visit(j+1, numerator*(p-1), denominator*p)
                and visit(j+1, numerator, denominator))

    excluded = visit(0, 1, 1)
    return excluded, nodes, deepest


def main():
    # Include 5 and 17 directly. The pure support uses the sentinel 1.
    bases = [1] + [r for r in range(5, 521) if r != F and prime(r)]
    results = {r: exclusion(r) for r in bases}
    survivors = [r for r, (excluded, _, _) in results.items() if not excluded]
    print("families, survivors, nodes, max nodes, max depth")
    print(len(bases), survivors, sum(row[1] for row in results.values()),
          max(row[1] for row in results.values()), max(row[2] for row in results.values()))
    assert not survivors

    small, tail = grid(1)
    pure = prod(Q(p-1, p) for p in small) * (1-Q(tail, SCALE))
    large = pure * (1-Q(F, (F-1)*262))
    minimum = (8*F*263+1)//3
    print("pure lower bound, large-r lower bound (millionths, rounded down)")
    print(10**6*pure//1, 10**6*large//1)
    assert large > Q(3*minimum+1, 4*minimum)


if __name__ == "__main__":
    main()
