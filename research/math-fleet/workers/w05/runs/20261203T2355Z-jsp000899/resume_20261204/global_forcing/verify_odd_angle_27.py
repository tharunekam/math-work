"""Exact rational local-type certificate for the 27-site circle theorem."""
from fractions import Fraction as F
from math import comb
from verify_odd_angle_28 import components

N = 27
Y_STAR = F(4545, 14)
Y = [F(a) for a in (
    '0 2655/14 1/2 1 16/7 75/28 75/28 75/28 81/28 75/28 75/28 '
    '837/308 75/28 75/28 39/14 3 1557/448 24/7 51/14 729/133 '
    '111/28 111/28 1209/308 111/28 111/28 15/4 8985/728'
).split()]
assert len(Y) == N


def edge_lhs(r, s, c):
    k = sum(c)
    m4, m5, m6 = (c.count(i) for i in (2,3,4))
    b4_degrees = m4 * (k - 1 - F(r+s, 6))
    b5 = m5 * (k - 3 - F(N-5, 10))
    b5_degrees = m5 * (k - 2 - F(r+s, 8))
    b6 = m6 * (k - 4 - F(N-6, 15))
    singleton = int(c == (1,)*6) - F(6*m6, 15)
    return (Y[r]+Y[s]+F(3,7)*b4_degrees+F(5,7)*b5+F(2,7)*b5_degrees
            +b6+F(9,14)*singleton+F(3,10)*m6)


def main():
    edge_count = 0
    for c in components():
        k = sum(c)
        for r in range(1,N):
            for s in range(r,N):
                if max(0,r+s-N) <= k < min(r,s):
                    assert edge_lhs(r,s,c) >= k
                    edge_count += 1
    for j in range((N+1)//2):
        d = N-1-j
        assert Y_STAR - j*Y[j] - d*Y[d] - F(3,4)*(d//5) >= F(3,2)*j*d
    upper, required = N*Y_STAR, 3*comb(N,3)
    assert upper == F(122715,14) < required == 8775
    print("edge types", edge_count)
    print("vertex types", (N+1)//2)
    print("weighted upper bound", upper)
    print("required triple identity", required)


if __name__ == '__main__':
    main()
