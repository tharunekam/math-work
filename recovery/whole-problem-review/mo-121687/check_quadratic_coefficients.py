from fractions import Fraction as F
from math import comb

def multiply(p, q):
    return [sum(p[i] * q[k-i] for i in range(k+1)) for k in range(3)]

def power(p, m):
    out = [F(1), F(0), F(0)]
    for _ in range(m):
        out = multiply(out, p)
    return out

cases = 0
for n in range(3, 101):
    m = 2*n-2
    for r in range(1, n):
        lhs = power([F(1), F(r), F(r*(n-1), 2)], m)
        hi = [F(1), F(m+2*(r-1), 2),
              F(comb(m, 2)+comb(2*(r-1), 2), 2)]
        lo = [F(1), F(r), F(comb(2*r, 2), 2)]
        rhs = multiply(power(hi, r), power(lo, n-r))
        assert lhs[0] == rhs[0] and lhs[1] == rhs[1]
        assert lhs[2]-rhs[2] == F((n-2)*r*(n-r), 2), (n, r)
        cases += 1
print(f"Exact rational checks: {cases} diagonal cases, n=3..100, every suffix size.")
