"""Exact finite checks for cubic division, discriminants and the deletion bound.

These tests do not certify the curve character-sum theorem or its asymptotic error.
"""
from itertools import product
from fractions import Fraction
from math import comb
import json


def cubic(x, m, q):
    return ((x + m[2]) * x * x + m[1]*x + m[0]) % q


def coefficients(labels, q):
    x, y, z = labels
    return (-x*y*z % q, (x*y+x*z+y*z) % q, -(x+y+z) % q)


def trials(q):
    # Include a separable trace-zero example when available, plus two other cubics.
    irred = []
    for m2 in range(q):
        for m0, m1 in product(range(q), repeat=2):
            m = (m0, m1, m2)
            if not any(cubic(u, m, q) == 0 for u in range(q)):
                irred.append(m)
                break
        if len(irred) == 3:
            break
    return irred


def check(q, m):
    root_list = {}
    for y in range(q):
        root_list.setdefault(y*y % q, []).append(y)
    offsets = 0
    full = 0
    leading = 0
    for b in range(q):
        C = 2*cubic(b, m, q) % q
        K = 2*(3*b+m[2]) % q
        L = 2*(3*b*b+2*m[2]*b+m[1]) % q
        for r,s in product(range(1,q), repeat=2):
            z = C*pow(r*s % q, -1, q) % q
            B = C*pow(r,-1,q) % q
            t = (s+B*pow(s,-1,q)) % q
            D = ((K-r-s-z)**2 - 4*(L-r*s-r*z-s*z)) % q
            Dt = (t*t+(6*r-2*K)*t+(K-r)**2-4*L+4*B) % q
            disc = ((6*r-2*K)**2-4*((K-r)**2-4*L+4*B)) % q
            assert D == Dt
            assert disc == -32*cubic(b-r,m,q)*pow(r,-1,q) % q and disc != 0
            xlabels = tuple((b-h) % q for h in (r,s,z))
            xp = coefficients(xlabels,q)
            h = K-r-s-z
            ys = [(b+(-h+d)*pow(2,-1,q)) % q for d in root_list.get(D,[])]
            assert len(ys) == len(set(ys))
            for y2 in ys:
                y3 = (2*b-h-y2) % q
                yp = coefficients((b,y2,y3),q)
                assert all((left+right-2*want) % q == 0 for left,right,want in zip(xp,yp,m))
            offsets += 1
            full += len(ys)
            leading += (len(ys) == 1)
    return offsets,full,leading


def main():
    ntrials = candidates = ordered = doubles = 0
    for q in (3,5,7,11,13,17,19,23,29,31):
        for m in trials(q):
            a,b,c = check(q,m)
            ntrials += 1
            candidates += a
            ordered += b
            doubles += c
    A,B = [8,-3,2,0],[-5,1,-1,0]
    table = [[A[i]+A[j]+j*B[i]+i*B[j] for j in range(4)] for i in range(4)]
    assert all(table[i][j] <= 16*(i==0 and j==0) for i,j in product(range(4),repeat=2))
    # Both sides are polynomials of degree at most four, so five points suffice.
    for k in range(5):
        a = Fraction(k,4)
        d = 1-a
        lhs = sum((A[i]+3*d*B[i])*comb(3,i)*d**i*a**(3-i) for i in range(4))
        assert lhs == a*(33*a**3-37*a**2+15*a-3)
    def p(a):
        return 33*a**3-37*a**2+15*a-3
    assert p(Fraction(62786708,10**8)) < 0 < p(Fraction(62786709,10**8))
    assert 74**2 < 4*99*15
    print(json.dumps({
        "cubic_trials":ntrials, "base_parameter_triples":candidates,
        "ordered_configurations_verified":ordered, "double_root_completions":doubles,
        "retention_threshold_interval":[".62786708",".62786709"],
        "deletion_certificate_table":table,
    }, indent=2))


if __name__ == "__main__":
    main()
