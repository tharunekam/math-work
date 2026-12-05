"""Finite stress controls for the smooth-model argument; requires mpmath."""
from decimal import Decimal, localcontext
from functools import lru_cache
from math import comb, factorial, log
import json
import mpmath as mp


def det_checks():
    mp.mp.dps = 160
    data = []
    for m in range(1, 6):
        scale = [mp.mpf(1) / (2*h) for h in range(1, m+1)]
        shifts = [mp.mpf('0.5') + mp.log(b) for b in scale]
        vandermonde = mp.fprod(shifts[j] - shifts[i] for j in range(m) for i in range(j))
        limit = mp.fprod(scale) * vandermonde * mp.fprod(factorial(j) for j in range(m))
        hankel = mp.matrix([[factorial(i+j) for j in range(m)] for i in range(m)])
        assert abs(mp.det(hankel) / mp.fprod(factorial(j)**2 for j in range(m)) - 1) < mp.mpf('1e-120')
        ratios = []
        for v in (100, 1000, 10000):
            columns = []
            for b, d in zip(scale, shifts):
                kernel = lambda x: 1 / mp.lambertw(mp.exp(x+d))
                deriv = list(mp.diffs(kernel, mp.mpf(v), m))
                columns.append([b * sum(comb(j, k) * deriv[k] for k in range(j+1)) for j in range(1,m+1)])
            mat = mp.matrix([[columns[h][r] for h in range(m)] for r in range(m)])
            ratio = mp.det(mat) * mp.mpf(v)**(m*m) / limit
            ratios.append(ratio)
        assert abs(ratios[2]-1) < abs(ratios[1]-1) < abs(ratios[0]-1)
        data.append({'m': m, 'ratios': [mp.nstr(value, 12) for value in ratios]})
    return data


@lru_cache(maxsize=None)
def rigorous_floor(n):
    # Decimal's correctly rounded logarithm lies between its two enclosing
    # neighbours. The wider multiplication context makes the products exact.
    with localcontext() as ctx:
        ctx.prec = 72
        x = Decimal(n).ln()
        lo, hi = x.next_minus(), x.next_plus()
        ctx.prec = 100
        lo *= n*n
        hi *= n*n
        assert int(lo) == int(hi)
        return int(lo), (lo+hi)/2


def collision_control(low, high, spans):
    # Float values screen candidates; the resulting finite examples are
    # checked by high-precision enclosures before they are recorded.
    buckets = {}
    for h in spans:
        for n in range(low, high+1-h):
            gap = (n+h)**2*log(n+h) - n*n*log(n)
            key = round(gap*2)
            if abs(gap-key/2) > 0.20:
                continue
            buckets.setdefault(key, {})[h] = n
    for key, candidates in sorted(buckets.items()):
        if len(candidates) != len(spans):
            continue
        with localcontext() as ctx:
            ctx.prec = 80
            mark_gaps = []
            real_gaps = []
            for h,n in sorted(candidates.items()):
                a, u = rigorous_floor(n)
                b, v = rigorous_floor(n+h)
                mark_gaps.append(b-a)
                real_gaps.append(v-u)
                # Model errors in these 72-digit log enclosures are <1e-55.
                assert abs(v-u-Decimal(key)/2) + Decimal('1e-50') < Decimal('.21')
            if len(set(mark_gaps)) == len(mark_gaps):
                continue
            return {'tested_indices': [low, high], 'target_twice': key, 'spans': spans,
                    'lower_indices': [candidates[h] for h in spans],
                    'floor_gaps': mark_gaps,
                    'true_gap_spread': str(round(max(real_gaps)-min(real_gaps),9))}
    raise ValueError('screen found no collision witness')


if __name__ == '__main__':
    print(json.dumps({'determinant_ratio_v': [100,1000,10000], 'controls': det_checks(),
                      'collisions': [collision_control(64, 8192, [1,2,3]),
                                     collision_control(20000, 150000, [1,2,3])] },indent=2))
