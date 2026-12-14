"""Exact rational adaptive rectangle certificates for the raw mixed-factor budget.
No eigenvalue computation or floating-point comparisons are used.
The input scalar inequalities are proved in the accompanying mathematical note.
"""
from fractions import Fraction as F
import json

L = F(2591, 12500)
M = F(41209, 390625)
TAU0 = F(943, 1350)


def check(E, k, fuel):
    assert E < F(1, 4)
    assert E < L + F(9, 20)*(1-TAU0)**2
    stack = [(F(0), F(1, 2), F(1, 2), F(1), 0)]
    rejected_slack = rejected_raw = splits = 0
    min_margin = None
    depth = 0
    while stack:
        r0, r1, lo, hi, d = stack.pop()
        depth = max(depth, d)
        u0, u1, v0 = 4*r0*r0, 4*r1*r1, 4*(1-r1)**2
        assert 0 <= u0 <= u1 <= 1 <= v0
        def0 = min(u0*(1-u0), u1*(1-u1))
        dist = max(F(0), lo-TAU0, TAU0-hi)
        budget = E-L-F(9, 20)*dist**2
        if budget < 0:
            rejected_slack += 1
            continue
        caps = [F(1)]
        if u1 < 1:
            caps.append((1-lo+E)/(1-u1))
        if def0 > 0:
            caps.append(budget/M/def0)
        if u0 > 0:
            caps.append((hi-L)/u0)
        ncap = min(caps)
        margin = v0*(1-k)-(v0-u0)*ncap-hi
        if margin > 0:
            rejected_raw += 1
            min_margin = margin if min_margin is None else min(min_margin, margin)
            continue
        assert d < fuel, (E, k, r0, r1, lo, hi, margin)
        splits += 1
        r, t = (r0+r1)/2, (lo+hi)/2
        stack.extend((a,b,c,e,d+1) for a,b in ((r0,r),(r,r1)) for c,e in ((lo,t),(t,hi)))
    assert rejected_slack + rejected_raw == 3*splits+1
    assert min_margin is not None and min_margin > 0
    return dict(energy_cap=str(E), mixed_mass_cap=str(k), fuel=fuel, max_depth=depth,
                rejected_slack=rejected_slack, rejected_raw=rejected_raw, splits=splits,
                min_raw_margin=str(min_margin))


def main():
    scenarios = [(F(11,50),F(7,100),7), (F(223,1000),F(3,100),8),
                 (F(28,125),F(3,200),8), (F(9,40),F(1,250),11)]
    results = [check(*s) for s in scenarios]
    print(json.dumps(dict(checked=True, method='exact rational adaptive bisection in both coordinates',
                          tau0=str(TAU0), L=str(L), M=str(M), results=results),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
