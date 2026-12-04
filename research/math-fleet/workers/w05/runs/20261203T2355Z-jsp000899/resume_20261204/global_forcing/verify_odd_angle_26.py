"""Exact rational local-type certificate for the 26-site circle theorem."""
from fractions import Fraction as F
from math import comb
from verify_odd_angle_28 import components

N = 26
Y_STAR = F(237389,792)
Y = [F(a) for a in (
    '0 0 1/2 1 57149/28512 82691/28512 93383/28512 105857/28512 '
    '57235/12672 48325/14256 43573/15840 223/88 241/96 21/8 45/16 '
    '3 51/16 27/8 57/16 15/4 371/96 169/44 57407/15840 24661/7920 '
    '70561/28512 156301/13200'
).split()]
assert len(Y) == N


def edge_lhs(r, s, c):
    k = sum(c)
    m4, m5, m6 = (c.count(i) for i in (2,3,4))
    b4_degrees = m4*(k - 1 - F(r+s,6))
    b5 = m5*(k - 3 - F(N-5,10))
    b5_degrees = m5*(k - 2 - F(r+s,8))
    b6 = m6*(k - 4 - F(N-6,15))
    b6_degrees = m6*(k - 3 - F(r+s,10))
    singleton = int(c==(1,)*6) - m6*(F(N+9,15)-F(r+s,10))
    return (Y[r] + Y[s] + F(3,8)*b4_degrees + F(5,24)*b5 + F(5,12)*b5_degrees
            + F(17,66)*b6 + F(49,66)*b6_degrees + F(235,792)*m6 + F(47,48)*singleton)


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
        assert Y_STAR - j*Y[j] - d*Y[d] - F(235,792)*F(5,2)*(d//5) >= F(3,2)*j*d
    upper, required = N*Y_STAR, 3*comb(N,3)
    assert upper == F(3086057,396) < required == 7800
    print("edge types", edge_count)
    print("vertex types", (N+1)//2)
    print("weighted upper bound", upper)
    print("required triple identity", required)


if __name__ == '__main__':
    main()
