"""Test x-coordinates of seed chords, tangents and all 2-torsion translates."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from itertools import combinations
import json
from math import gcd, isqrt, prod
import sys


def project(data):
    u, v, aa = data
    root = {a: (isqrt(1 + a*u), isqrt(1 + a*v)) for a in aa}
    hits = []
    count = Counter()
    for a, b, c in combinations(aa, 3):
        g = gcd(a, b, c)
        slopes = tuple(z//g for z in (a, b, c))
        A = prod(slopes)
        B = sum(i*j for i, j in combinations(slopes, 2))
        C = sum(slopes)
        pu = (u*g, prod(root[z][0] for z in (a, b, c)))
        pv = (v*g, prod(root[z][1] for z in (a, b, c)))
        seed = [(0, 1), pu, pv]
        # T_i(x) = -1/i + ((i-j)(i-k))/(A*(i*x+1)).
        torsion = [(i, A//i, (i-j)*(i-k)) for i, j, k in
                   (slopes, (slopes[1], slopes[2], slopes[0]), (slopes[2], slopes[0], slopes[1]))]
        coords = {(x, 1) for x, _ in seed}
        for i, (x, y) in enumerate(seed):
            for z, w in seed[i:]:
                h = z-x
                for s in ((w-y, w+y) if h else (3*A*x*x+2*B*x+C,)):
                    h2 = h*h if h else 4*y*y
                    N = s*s-(B+A*(x+z))*h2
                    D = A*h2
                    coords.add((N, D))
        new = set()
        def test(N, D):
            if D < 0:
                N, D = -N, -D
            if D == 0 or N <= 8192*D:
                return
            x, r = divmod(N, D)
            if r == 0 and x not in (pu[0], pv[0]):
                new.add(x)
        for N, D in coords:
            test(N, D)
            for i, jk, diff in torsion:
                h = i*N+D
                test(diff*D-jk*h, A*h)
        if new:
            marks = []
            for x in sorted(new | {pu[0], pv[0]}):
                y2 = prod(1+k*x for k in slopes)
                y = isqrt(y2)
                assert y*y == y2
                marks.append([x, y])
            hits.append([slopes, marks])
            if len(marks) >= 6:
                print('SIX', slopes, marks, flush=True)
        count['occurrences'] += 1
        count['rational_abscissas_before_torsion'] += len(coords)
    return {'pair': [u, v], 'counts': count, 'hits': hits}


if __name__ == '__main__':
    source, dest = sys.argv[1:]
    with gzip.open(source, 'rt') as stream:
        rows = [json.loads(line) for line in stream]
    total = Counter()
    rich = {}
    with gzip.open(dest, 'wt') as stream, ProcessPoolExecutor(max_workers=2) as pool:
        for row in pool.map(project, rows, chunksize=2):
            print(json.dumps(row, separators=(',', ':')), file=stream)
            total.update(row['counts'])
            for slopes, marks in row['hits']:
                rich.setdefault(tuple(slopes), set()).update(x for x, _ in marks)
    print(json.dumps({'counts': total, 'distinct_with_new_large_mark': len(rich),
                      'histogram': Counter(map(len, rich.values()))}, sort_keys=True))
