"""Check every sixfold digit sum and all affine lines in the original prime field."""
from collections import Counter
from math import isqrt

def is_prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))

def verify(n):
    p = 36 * n * n + 1
    while not is_prime(p):
        p += 2
    m = 6 * n
    points = [(a + m * b, b) for a in range(n) for b in range(n)]
    side = 6 * (n - 1) + 1
    sums = {(a + m * b) % p for a in range(side) for b in range(side)}
    assert len(sums) == side * side and 36 * n * n < p < 72 * n * n
    best = max(max(Counter((y - c * x) % p for x, y in points).values()) for c in range(p))
    assert best == n and len(dict(points)) == n * n
    return n, p, len(points), len(sums), p * p, best

if __name__ == "__main__":
    for size in (2, 3, 4, 6, 8, 12, 16, 20, 24, 32):
        print(*verify(size))
