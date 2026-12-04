"""Exact bounded certificate of the simultaneous 3/5 and 3/7 multiple classifications."""
from math import isqrt


def enumerate_pair(index, cutoff):
    rows = []
    tested = 0
    positive_three = 0
    for a in range(1, isqrt(cutoff) + 1):
        for b in range(a + 1, (cutoff - 1) // a + 1):
            p = a * b
            for u in range(1, 11 + isqrt(28 * p + 120)):
                tested += 1
                c = a + b + u
                C = p * c
                D = u*u - 4*p
                T = u * (u+2*a) * (u+2*b)
                if D == 0 or 8*T % (D*D):
                    continue
                positive_three += 1
                x3 = 8*T // (D*D)
                U = D**3 - 32*C*T
                W = 4*T*T - U
                if index == 5:
                    numerator, denominator = 8*T*D*W, U*U
                else:
                    V = 128*C*T**3 - D**3*U
                    numerator, denominator = 8*T*D*W*(D**3*W - U*U), V*V
                if denominator and numerator > 0 and numerator % denominator == 0:
                    x = numerator // denominator
                    for witness in (x3, x):
                        value = (1+a*witness)*(1+b*witness)*(1+c*witness)
                        assert isqrt(value)**2 == value
                    rows.append((a,b,c,x3,x))
    return tested, positive_three, rows


if __name__ == "__main__":
    assert enumerate_pair(5, 1024) == (463558, 5393, [(3,8,35,1,1)])
    assert enumerate_pair(7, 4096) == (4236989, 18062, [])
    print("PASS")
