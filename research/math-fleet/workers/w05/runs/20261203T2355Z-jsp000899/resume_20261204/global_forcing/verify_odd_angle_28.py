"""Exact rational positive linear-combination check for the 28-label obstruction."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb

N = 28
# End-incidence multipliers y_j in increasing degree j, followed separately
# by the multiplier y_* for the single total-vertex equation.
Y = [F(a) for a in (
    '0 4453/21 1/2 10/9 2809/1428 59/21 59/21 59/21 3 '
    '67/21 71/21 710/231 59/21 59/21 59/21 3 67/21 71/21 '
    '25/7 79/21 2503/420 83/21 83/21 284/77 71/21 25/7 79/21 814/63'
).split()]
Y_STAR = F(2442, 7)
assert len(Y) == N


def components():
    yield ()
    for size in range(1, 7):
        for c in combinations_with_replacement(range(1, 5), size):
            if len(c) > 3 and max(c) != 1:
                continue
            if 4 in c and sum(c) > 6:
                continue
            yield c


def edge_lhs(r, s, c):
    k = sum(c)
    m4, m5, m6 = (c.count(i) for i in (2, 3, 4))
    b4 = m4 * (k - 2 - F(N-4, 6))
    b4_degrees = m4 * (k - 1 - F(r+s, 6))
    b5 = m5 * (k - 3 - F(N-5, 10))
    b6 = m6 * (k - 4 - F(N-6, 15))
    singleton = int(c == (1,)*6) - F(6*m6, 15)
    return (Y[r] + Y[s] + F(1,18)*b4 + F(8,21)*b4_degrees
            + F(145,357)*b5 + b6 + F(8,21)*singleton)


def main():
    types = list(components())
    edge_count = 0
    for r in range(1, N):
        for s in range(r, N):
            for c in types:
                k = sum(c)
                if max(0, r+s-N) <= k < min(r,s):
                    assert edge_lhs(r,s,c) >= k
                    edge_count += 1
    for j in range(N//2):
        d = N-1-j
        assert Y_STAR-j*Y[j]-d*Y[d] >= F(3,2)*j*d
    upper, required = N*Y_STAR, 3*comb(N,3)
    assert upper == 9768 < required == 9828
    print("edge types", edge_count)
    print("vertex types", N//2)
    print("weighted upper bound", upper)
    print("required triple identity", required)


if __name__ == '__main__':
    main()
