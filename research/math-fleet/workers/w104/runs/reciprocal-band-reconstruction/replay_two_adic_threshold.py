#!/usr/bin/env python3
"""Exact arithmetic replay of the widened reciprocal equal-split regime.
No differential-uniformity claim or Lean verification is made here.
"""
from math import gcd
import json
import sys
from sympy import factorint, divisors

def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

def direct(h):
    q = 1 << h
    S = q*q-q+1
    T = q+1
    C = (h+2)//2
    candidates = units = 0
    kept = set()
    for k in range(1, (h+C)//2+1):
        A = 1 << k
        for a in range(1, A, 2):
            s = (q*q//A)*a
            if not 0 < s < S:
                continue
            candidates += 1
            try:
                t = -s*pow(2*T*s+1, -1, S) % S
            except ValueError:
                continue
            units += 1
            assert 0 < t < S
            l = 2*h-v2(t)
            c = k+l-h
            if 2 <= c <= C and (k < l or (k == l and s <= t)):
                kept.add((s,t))
    return candidates, units, kept

def factor_pairs(h):
    q = 1 << h
    M = 2*q-1
    S = q*q-q+1
    C = (h+2)//2
    P = list(factorint(M))
    vs = [1]
    for p in P:
        vs += [v*p for v in vs]
    checked = 0
    pairs = set()
    for v in vs:
        for U in divisors(M//v):
            W = M//v//U
            if U > W:
                continue
            checked += 1
            total = U+W
            if total % 6:
                continue
            j = v2(total)-1
            if j < 0:
                continue
            V = 1 << j
            w = total//(6*V)
            assert 6*V*w == total and w % 2
            c = h-2*j
            if not 2 <= c <= C:
                continue
            k = (h+c)//2
            assert 2*k == h+c
            a, b = v*w*U, v*w*W
            A = 1 << k
            if not (0 < a <= b < A and a % 2 and b % 2):
                continue
            s, t = (q*q//A)*a, (q*q//A)*b
            if not (0 < s <= t < S):
                continue
            assert gcd(2*(q+1)*s+1,S) == 1
            assert (2*(q+1)*s*t+s+t) % S == 0
            assert t == -s*pow(2*(q+1)*s+1,-1,S)%S
            pairs.add((s,t))
    return checked, pairs

def main(stop=28):
    reports = []
    for h in range(2, stop+1):
        q = 1 << h
        sharp = (q*q//2, q*(q-1)//2)
        candidates, units, direct_kept = direct(h)
        checked, factors = factor_pairs(h)
        assert sharp in direct_kept
        assert direct_kept-{sharp} == factors, (h, direct_kept, factors)
        row = {'h': h, 'candidates': candidates, 'units': units,
               'divisor_pairs': checked, 'nonsharp_pairs': len(factors),
               'pairs': sorted(factors)}
        reports.append(row)
        print(json.dumps(row), flush=True)
    print(json.dumps({'total_candidates': sum(r['candidates'] for r in reports),
                      'total_units': sum(r['units'] for r in reports),
                      'total_divisor_pairs': sum(r['divisor_pairs'] for r in reports),
                      'total_nonsharp_pairs': sum(r['nonsharp_pairs'] for r in reports)}), flush=True)
if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 28)
