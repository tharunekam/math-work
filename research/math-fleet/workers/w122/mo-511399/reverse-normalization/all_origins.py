"""Exhaust all rational origins supporting even one abscissa of a torsion-closed source pool."""
from bisect import bisect_left, bisect_right
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json, sys
from pell_fibers import factors
from reverse_points import ball, scale

@lru_cache(maxsize=8192)
def factored(n):
    return factors(n)

def quotients(W, D, top):
    if top <= 500000:
        return range(2,top+1),'range'
    common=gcd(W,D)
    w,d=W//common,D//common
    fs=Counter(factored(w)); fs.update(factored(w+d))
    tau=prod(e+1 for e in fs.values())
    if tau>top and top<=50000000:
        return range(2,top+1),'range'
    lows,highs=sorted((w+2*d,w+top*d))
    sides=[[1],[1]]
    for prime,power in sorted(fs.items(),key=lambda pair:-pair[1]):
        side=min(range(2),key=lambda j:len(sides[j]))
        sides[side]=[v*prime**i for v in sides[side] for i in range(power+1) if v*prime**i<=highs]
    left,right=sides;right.sort();qs=[]
    for v in left:
        lo=bisect_left(right,(lows+v-1)//v);hi=bisect_right(right,highs//v)
        for i in range(lo,hi):
            q,r=divmod(v*right[i]-w,d)
            if not r and 2<=q<=top:qs.append(q)
    return qs,'divisors'

def inspect(E, Z, stats, models):
    den = lcm(*(e.denominator for e in E))
    E = sorted((int(e * den) for e in E))
    Z = {x * den for x in Z if x * den > E[-1]}
    stats['outer'] += len(Z)
    for z in Z:
        choices = [((z.numerator - z.denominator * e - 1) // (z.denominator * (E[-1] - e)), z.numerator - z.denominator * e, e) for e in E[:2]]
        top, W, e = min(choices)
        stats['largest_origin_loop'] = max(stats['largest_origin_loop'], top)
        if top < 2:
            continue
        nums = [z.numerator - z.denominator * f for f in E]
        ds = [z.denominator * (e - f) for f in E]
        D = min((v for v in ds if v),key=lambda v: (W//gcd(W,v)).bit_length()+((W+v)//gcd(W,v)).bit_length())
        qs, method = quotients(W, D, top)
        stats[method + '_point_count'] += 1
        stats['tested_divisors_or_indices'] += len(qs)
        for q in qs:
            if any((v * q % (W + d * q) for v, d in zip(nums, ds))):
                continue
            origin = Q(W, z.denominator * q) + e
            ds0 = [origin - f for f in E]
            h = scale(ds0)
            slopes = tuple(sorted((int(h / u) for u in ds0)))
            assert gcd(*slopes) == 1
            x = (z - origin) / h
            assert x.denominator == 1 and x > 0
            x = x.numerator
            value = prod((1 + a * x for a in slopes))
            y = isqrt(value)
            if y * y == value:
                models.setdefault(slopes, {})[x] = y
                stats['square_incidences'] += 1

def check(job):
    model, radius = job
    roots = tuple(map(Q, model['roots']))
    xs = ball(roots, model['points'], radius)
    stats = Counter(points=len(xs))
    out = {}
    for sign in (1, -1):
        inspect([sign * r for r in roots], {sign * x for x in xs}, stats, out)
    return {'id': model['id'], 'stats': dict(stats), 'models': [[k, sorted(v.items())] for k, v in sorted(out.items())]}

def run(path, radius, out):
    source = json.loads(Path(path).read_text())
    allstats = Counter()
    found = {}
    top = 0
    with ProcessPoolExecutor(max_workers=2) as pool, Path(out).open('w', buffering=1) as records:
        for r in pool.map(check, ((s, radius) for s in source)):
            print(json.dumps(r, separators=(',', ':')), file=records)
            c = r['stats'].copy()
            top = max(top, c.pop('largest_origin_loop', 0))
            allstats.update(c)
            for k, v in r['models']:
                found.setdefault(tuple(k), {}).update(v)
    print('sources', len(source), 'radius', radius, 'counts', dict(allstats), 'largest_quotient', top, 'models', len(found), 'histogram', dict(Counter((len(v) for v in found.values()))), flush=True)
if __name__ == '__main__':
    run(sys.argv[1], int(sys.argv[2]), sys.argv[3])
