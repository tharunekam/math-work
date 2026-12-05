"""Integer arithmetic for the companion divisibility when n+1 has rank <=3."""
from fractions import Fraction as F
from math import gcd, isqrt, prod


def prime(p):
    return p > 1 and all(p % k for k in range(2, isqrt(p)+1))


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


def check():
    # With 3 absent from n+1, every nonpure p>3 allows at most one parity in a.
    nonpure = F(2, 3) * (F(5*7, 4*6)-1)
    universal = F(1, 2) * (1-nonpure)
    require(universal == F(25, 72), "3-free successor")
    # n+1 divisible by 3: the 2,3 part excludes the base 3 in n.
    rect = [1+2**a * 3**e for a in range(1, 8) for e in range(5)]
    ps = [p for p in rect if p >= 5 and prime(p)]
    B = prod(F(p-1, p) for p in ps) * (1-F(371, 20736))
    no5 = prod(F(p-1, p) for p in ps if p != 5) * (1-F(371, 20736))
    require(no5 == B * F(5, 4), "exclude prime dividing successor")
    h7 = B * (1-F(3, 2*(7-1)))
    h5 = no5 * (1-F(3, 2*(5-1)))
    require(min(B, h7, h5) > universal, "3-smooth branches")
    require(universal > F(26, 3*25), "quotient at least 3 above 24")
    found = []
    for n in range(1, 25):
        phi = sum(gcd(n, k) == 1 for k in range(1, n+1))
        if (n+1) % phi == 0:
            found.append((n, (n+1)//phi))
    require(found == [(1, 2), (2, 3), (3, 2), (15, 2)], "small sweep")
    print("nonpure reciprocal bound when 3 does not divide n+1:", nonpure)
    print("uniform lower Euler bound for odd n:", universal)
    print("2,3 baseline:", B)
    print("odd companion >=7 or equal to 5:", h7, h5)
    print("all small divisibility solutions (n, quotient):", found)


if __name__ == "__main__":
    check()
