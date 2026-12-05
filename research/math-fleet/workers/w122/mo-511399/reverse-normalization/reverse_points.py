"""Reverse-normalize a rational Mordell--Weil point ball without assuming the origin lies in it."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json, sys

def add(P, T, A, B):
    if P is None:
        return T
    if T is None:
        return P
    x, y = P
    z, w = T
    if x == z:
        if y == -w:
            return None
        slope = (3 * x * x + 2 * A * x + B) / (2 * y)
    else:
        slope = (w - y) / (z - x)
    v = slope * slope - A - x - z
    return (v, slope * (x - v) - y)

def ball(roots, seeds, radius):
    A = -sum(roots)
    B = sum((e * f for e, f in combinations(roots, 2)))
    seeds = {(Q(x), abs(Q(y))) for x, y in seeds if Q(y)}
    for x, y in seeds:
        assert y * y == prod((x - e for e in roots))
    seen = {None}
    front = {None}
    signed = {(x, s * y) for x, y in seeds for s in (1, -1)}
    for _ in range(radius):
        next_front = {add(u, v, A, B) for u in front for v in signed} - seen
        seen.update(next_front)
        front = next_front
    result = set()
    for P in seen:
        if P is None:
            continue
        x, y = P
        if y == 0:
            continue
        assert y * y == prod((x - e for e in roots))
        result.add(x)
        for e in roots:
            f, g = [z for z in roots if z != e]
            result.add(e + (e - f) * (e - g) / (x - e))
    return result

def scale(ds):
    return Q(lcm(*(d.numerator for d in ds)), gcd(*(d.denominator for d in ds)))

def gcd_rat(values):
    return Q(gcd(*(v.numerator for v in values)), lcm(*(v.denominator for v in values)))

def normalize(E, Z, need, stats, models, origin, seen):
    if origin in seen:
        return
    seen.add(origin)
    stats['rational_origins_tested'] += 1
    d = [origin - e for e in E]
    h = scale(d)
    slopes = tuple(sorted((int(h / r) for r in d)))
    assert all(((h / r).denominator == 1 for r in d)) and gcd(*slopes) == 1
    hits = [int(t) for z in Z if z > origin and (t := ((z - origin) / h)).denominator == 1]
    if len(hits) < need:
        return
    marks = {}
    for x in hits:
        value = prod((1 + a * x for a in slopes))
        y = isqrt(value)
        if y * y != value:
            return
        marks[x] = y
    models.setdefault(slopes, {}).update(marks)
    stats['validated_origins'] += 1

def chart(roots, coords, need, stats, models):
    m = lcm(*(z.denominator for z in roots))
    E = sorted((int(z * m) for z in roots))
    Z = sorted((z * m for z in coords if z * m > E[2]))
    stats['charts'] += 1
    stats['outer_coordinates'] += len(Z)
    if len(Z) < need:
        return
    es = [E[2] - E[0], E[2] - E[1]]
    data = [(z.denominator, z.numerator - E[0] * z.denominator, z.numerator - E[1] * z.denominator) for z in Z]
    edges = [set() for z in Z]
    for i, (d, a, b) in enumerate(data):
        for j in range(i + 1, len(Z)):
            f, c, g = data[j]
            den = d // gcd(d, f) * f
            if min(a, c) <= es[0] * den or min(b, g) <= es[1] * den:
                continue
            if gcd(a, c) > es[0] * den and gcd(b, g) > es[1] * den:
                edges[i].add(j)
    stats['edges'] += sum(map(len, edges))
    seen = set()

    def cliques(nodes, available):
        if len(nodes) == need:
            stats['cliques'] += 1
            points = [Z[i] for i in nodes]
            choices = []
            for e in E[:2]:
                g = gcd_rat([z - e for z in points])
                den = g.denominator * (E[2] - e)
                choices.append(((g.numerator - 1) // den, g, e))
            maxq, g, e = min(choices)
            stats['largest_origin_loop'] = max(stats['largest_origin_loop'], maxq)
            for q in range(1, maxq + 1):
                o = e + g / q
                if o >= points[0]:
                    continue
                if all((((z - f) / (o - f)).denominator == 1 for f in E for z in points)):
                    normalize(E, Z, need, stats, models, o, seen)
            return
        for j, i in enumerate(available):
            if len(nodes) + len(available) - j < need:
                break
            nxt = [v for v in available[j + 1:] if v in edges[i]]
            if len(nodes) + 1 + len(nxt) >= need:
                cliques(nodes + [i], nxt)
    cliques([], list(range(len(Z))))

def run_model(job):
    model, radius, need = job
    R = tuple(map(Q, model['roots']))
    X = ball(R, model['points'], radius)
    stats = Counter(unique_points=len(X))
    results = {}
    for pole in [None, *R]:
        if pole is None:
            E = R
            Z = X
        else:
            E = [Q(0), *(1 / (r - pole) for r in R if r != pole)]
            Z = {1 / (x - pole) for x in X if x != pole}
        for sign in (1, -1):
            chart([sign * e for e in E], {sign * x for x in Z}, need, stats, results)
    return {'id': model['id'], 'stats': dict(stats), 'models': [[k, sorted(v.items())] for k, v in sorted(results.items())]}

def run(path, radius, need, out):
    models = json.loads(Path(path).read_text())
    hist = Counter()
    allhits = {}
    maxloop = 0
    with ProcessPoolExecutor(max_workers=2) as pool, Path(out).open('w', buffering=1) as records:
        for row in pool.map(run_model, ((model, radius, need) for model in models), chunksize=1):
            print(json.dumps(row, separators=(',', ':')), file=records)
            counts = row['stats'].copy()
            maxloop = max(maxloop, counts.pop('largest_origin_loop', 0))
            hist.update(counts)
            for slopes, xs in row['models']:
                found = allhits.setdefault(tuple(slopes), {})
                found.update(xs)
                if len(found) >= 6:
                    print('SIX', slopes, sorted(found.items()), flush=True)
    print('sources', len(models), 'radius', radius, 'need', need, 'counts', dict(hist), 'maxloop', maxloop, 'models', len(allhits), 'hist', dict(Counter((len(x) for x in allhits.values()))), flush=True)
if __name__ == '__main__':
    run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
