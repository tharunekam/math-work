"""Exact integer smoke test of the weighted-sum and interval extension."""
from itertools import product
from math import prod
import json


def falling(n, k):
    return prod(range(n-k+1, n+1)) if k <= n else 0


def denominator(q, extra, r):
    return falling(6*q+extra, r)**3


def numerator(q, extra, rows):
    return sum(w*prod(falling(q-extra, k) for k in ks) for w, ks in rows)


def main():
    patterns = steps = intervals = instances = 0
    for extra in range(9):
        for r in range(9):
            q0 = max(extra+r+1, (10*extra+9*r+2)//3)
            for q in (q0, q0+1, q0+7):
                rows = [(1+sum((i+1)*k for i,k in enumerate(ks)), ks)
                        for ks in product(range(r+1), repeat=4) if sum(ks)<=2*r]
                d0 = denominator(q, extra, r)
                d1 = denominator(q+1, extra, r)
                for w, ks in rows:
                    assert w*prod(falling(q+1-extra,k) for k in ks)*d0 <= w*prod(falling(q-extra,k) for k in ks)*d1
                    patterns += 1
                f0 = numerator(q, extra, rows)
                assert d0 > 0
                assert numerator(q+1, extra, rows)*d0 <= f0*d1
                steps += 1
                for delta in (0,1,2,5,11):
                    assert numerator(q+delta, extra, rows)*d0 <= f0*denominator(q+delta, extra, r)
                    intervals += 1
                instances += 1
    print(json.dumps(dict(instances=instances,weighted_pattern_checks=patterns,sum_step_checks=steps,interval_checks=intervals,passed=True),sort_keys=True))


if __name__ == '__main__':
    main()
