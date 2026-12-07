"""Construct exact rational five-grid stars using only integer and rational arithmetic."""
import argparse
import json
from fractions import Fraction as F
from math import isqrt

P = 1847
T = tuple(4**j for j in range(5))
SEED = (219, 3012, 6696, 13512, 25464)


def lagrange(values, x):
    total = F(0)
    for j, y in enumerate(values[:3]):
        weight = F(1)
        for i, t in enumerate(T[:3]):
            if i != j:
                weight *= F(x-t, T[j]-t)
        total += weight*y
    return total


def defect(values):
    return tuple(values[j] - lagrange(values, T[j]) for j in (3, 4))


def residual(value, modulus):
    return (value.numerator * pow(value.denominator, -1, modulus)) % modulus


def construct(levels):
    assert levels >= 5
    target_c = 16**levels+4
    target = tuple(target_c*t-3-t*t for t in T)
    precision = 1
    while True:
        scale = P*P*precision + 1
        raw = []
        for radicand, seed in zip(target, SEED):
            near = isqrt(radicand*scale**2)
            base = seed*scale
            k = (near-base+P*P//2)//(P*P)
            raw.append(F(base + k*P*P, scale))
        m = defect([2*x for x in raw])
        n = defect([2*x*t for x, t in zip(raw, T)])
        rhs = defect([-x*x for x in raw])
        det = m[0]*n[1]-m[1]*n[0]
        assert residual(det, P) != 0
        u = (rhs[0]*n[1]-rhs[1]*n[0])/det
        v = (m[0]*rhs[1]-m[1]*rhs[0])/det
        q = tuple(x+u+v*t for x,t in zip(raw,T))
        squares = tuple(x*x for x in q)
        assert defect(squares) == (0,0)
        neg_a = lagrange(squares, 0)
        at_one, at_two = lagrange(squares, 1), lagrange(squares, 2)
        neg_b = (at_two-2*at_one+neg_a)/2
        c = at_one-neg_a-neg_b
        a,b = -neg_a,-neg_b
        assert [residual(z,P*P) for z in (a,b,c)] == [z % (P*P) for z in (2967488,1847,3017296)]
        if min(a,b,c) > 0 and min(c*4**j-a-b*16**j for j in range(levels)) > 0:
            break
        precision *= 2
    for j in range(levels):
        t=4**j
        r=c*t-a-b*t*t
        assert residual(r,P) != 0
        if j<5:
            assert q[j]*q[j] == r
    return {"levels":levels,"denominator_scale":scale,
            "a":[a.numerator,a.denominator],"b":[b.numerator,b.denominator],
            "c":[c.numerator,c.denominator],"first_five_projections":[[x.numerator,x.denominator] for x in q]}


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("levels",type=int,nargs="*",default=[5,7,12,20])
    args=parser.parse_args()
    assert all(P%k for k in range(2,isqrt(P)+1))
    assert 2967488*pow(3017296,-1,P)%P==93 and pow(93,(P-1)//2,P)==P-1
    print(json.dumps([construct(n) for n in args.levels],indent=2))
