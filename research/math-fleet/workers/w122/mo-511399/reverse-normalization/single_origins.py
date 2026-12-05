"""Construct every valid rational origin for one source mark up to an explicit integral quotient bound."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json, sys
from reverse_points import ball, scale

def inspect(E, Z, cap, stats, models):
    den = lcm(*(x.denominator for x in E))
    E = sorted((int(e * den) for e in E))
    Z = {x * den for x in Z if x * den > E[-1]}
    stats['charts'] += 1
    stats['outer'] += len(Z)
    origins = {}
    for z in Z:
        choices = []
        for e in E[:2]:
            W = z.numerator - z.denominator * e
            choices.append(((W - 1) // (z.denominator * (E[-1] - e)), W, e))
        maxq, W, e = min(choices)
        stats['max_outer_quotient'] = max(stats['max_outer_quotient'], maxq)
        if maxq > cap:
            stats['truncated_points'] += 1
        nums = [z.numerator - z.denominator * f for f in E]
        ds = [z.denominator * (e - f) for f in E]
        for q in range(2, min(maxq, cap) + 1):
            if any((v * q % (W + D * q) for v, D in zip(nums, ds))):
                continue
            o = Q(W, z.denominator * q) + e
            if o not in origins:
                d = [o - f for f in E]
                h = scale(d)
                slopes = tuple(sorted((int(h / u) for u in d)))
                assert gcd(*slopes) == 1
                origins[o] = (h, slopes)
            h, slopes = origins[o]
            x = (z - o) / h
            assert x.denominator == 1 and x > 0
            x = x.numerator
            y2 = prod((1 + a * x for a in slopes))
            y = isqrt(y2)
            if y * y == y2:
                models.setdefault(slopes, {})[x] = y
                stats['square_incidences'] += 1
    stats['arithmetic_origins'] += len(origins)

def work(job):
    row, radius, cap = job
    R = tuple(map(Q, row['roots']))
    X = ball(R, row['points'], radius)
    stats = Counter(seeds=len(X))
    models = {}
    for pole in [None, *R]:
        if pole is None:
            E = R
            Z = X
        else:
            E = [Q(0), *(1 / (r - pole) for r in R if r != pole)]
            Z = {1 / (x - pole) for x in X if x != pole}
        for sign in (1, -1):
            inspect([sign * v for v in E], {sign * v for v in Z}, cap, stats, models)
    return {'id': row['id'], 'stats': dict(stats), 'models': [[abc, sorted(xs.items())] for abc, xs in sorted(models.items())]}

def run(src, radius, cap, out):
    rows = json.loads(Path(src).read_text())
    stats = Counter()
    found = {}
    worst = 0
    with ProcessPoolExecutor(max_workers=2) as pool, Path(out).open('w', buffering=1) as o:
        for result in pool.map(work, ((s, radius, cap) for s in rows)):
            print(json.dumps(result, separators=(',', ':')), file=o)
            t = result['stats'].copy()
            worst = max(worst, t.pop('max_outer_quotient', 0))
            stats.update(t)
            for abc, xs in result['models']:
                found.setdefault(tuple(abc), {}).update(xs)
    print('sources', len(rows), 'radius', radius, 'cap', cap, 'worst', worst, 'counts', dict(stats), 'normalized', len(found), 'hist', dict(Counter((len(v) for v in found.values()))), flush=True)
if __name__ == '__main__':
    run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
