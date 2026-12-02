#!/usr/bin/env python3
"""Exact single-factor oracle for the Shallit critical-border problem.

No large search, no Lean verdict. Python 3 standard library only.
A failed sufficient classifier is NOT a singular Hankel counterexample.
"""
import argparse
import json
from fractions import Fraction as F
from math import gcd, lcm
from functools import reduce
from shallit_certificate_check import term, det_bareiss


def solve(a, b):
    n = len(a)
    w = [[F(x) for x in row] + [F(y)] for row, y in zip(a, b)]
    for j in range(n):
        p = next((i for i in range(j, n) if w[i][j]), None)
        if p is None:
            raise ValueError('singular leading block')
        w[j], w[p] = w[p], w[j]
        v = w[j][j]
        w[j] = [x / v for x in w[j]]
        for i in range(n):
            if i != j and w[i][j]:
                v = w[i][j]
                w[i] = [x - v*y for x, y in zip(w[i], w[j])]
    return [row[-1] for row in w]


def analyze(k, d, direct_minors=False):
    if k < 0 or d < 1:
        raise ValueError('require k >= 0 and d >= 1')
    s = [term(k+i) for i in range(2*d+1)]
    h = [s[i:i+d] for i in range(d)]
    b = s[d:2*d]
    t = s[2*d]
    signed = det_bareiss(h)
    out = dict(k=k, leading_order=d, word=s, leading_det=signed,
               actual_next_letter=t, literal_square=s[:d] == s[d:2*d])
    if not signed:
        out['status'] = 'leading_block_singular_check_separately'
        return out
    y = solve(h, b)
    q = lcm(*(x.denominator for x in y))
    u = [int(q*x) for x in y]
    assert all(sum(x*v for x,v in zip(row,u)) == q*a for row,a in zip(h,b))
    assert reduce(gcd, u, q) == 1
    D = abs(signed)
    assert D % q == 0
    g = D // q
    z = sum((F(a)*x for a,x in zip(b,y)), F(0))
    border = [s[i:i+d+1] for i in range(d+1)]
    det = det_bareiss(border)
    assert det == signed*(t-z)
    if direct_minors:
        actual_g = D
        for j in range(d):
            a = [row[:] for row in h]
            for i in range(d):
                a[i][j] = b[i]
            actual_g = gcd(actual_g, det_bareiss(a))
        assert actual_g == g
    witness = u + [-q]
    dots = [sum(x*v for x,v in zip(row,witness)) for row in border]
    assert dots[:-1] == [0]*d and dots[-1] == q*(z-t)
    if z.denominator == 1:
        assert D % (q*q) == 0
    out.update(status='actual_singular_extension' if not det else 'nonsingular_extension',
               D=D, g=g, denominator_q=q, predictor=[z.numerator,z.denominator],
               integral_predictor=z.denominator == 1, D_divides_g_squared=g*g % D == 0,
               index_deficit=D//gcd(D,g*g), border_det=det,
               primitive_kernel_candidate=witness, candidate_row_products=dots,
               exact_singular_witness=not any(dots), direct_minors_checked=direct_minors)
    return out


def selftest():
    cases = 0
    for d in range(1, 13):
        for k in range(32):
            r = analyze(k,d,True)
            assert r['leading_det'] and r['border_det']
            assert not r['exact_singular_witness']
            cases += 1
    # Historical exact recoding obstruction: original matrix is nonsingular.
    r = analyze(189,10,True)
    assert r['border_det'] == -32
    print(json.dumps(dict(status='PASS', bounded_direct_minor_cases=cases+1,
                          scope='tool validation only; no all-order theorem or Lean check')))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('k', type=int, nargs='?')
    p.add_argument('d', type=int, nargs='?')
    p.add_argument('--direct-minors', action='store_true')
    p.add_argument('--self-test', action='store_true')
    a = p.parse_args()
    if a.self_test:
        selftest()
    elif a.k is None or a.d is None:
        p.error('provide k and d or --self-test')
    else:
        print(json.dumps(analyze(a.k,a.d,a.direct_minors),indent=2))
