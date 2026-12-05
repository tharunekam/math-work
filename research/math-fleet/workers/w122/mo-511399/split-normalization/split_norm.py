"""Enumerate every coefficient b at matching anchor and extra square classes by divisor pairs."""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json, sys
from effective_quad import sf, known_factors, model, marks

@lru_cache(maxsize=1024)
def lower_factors(K):
    ds = [1]
    for p, e in known_factors(K).items():
        ds = [v * p ** i for v in ds for i in range(2 * e + 1) if v * p ** i < K]
    return [l for l in ds if l < K]

def block(job):
    a, t, P, Q, maxx, check = job
    found = defaultdict(dict)
    count = 0
    n = P * P
    m = Q * Q * (1 + a * t)
    N = m * t
    d = sf(1 + a * t)
    if m == n or (m - n) % t or (m - n) // t % gcd(m, n):
        return (count, found)
    for v in range(1, isqrt((1 + a * maxx) // d) + 1):
        x, rem = divmod(d * v * v - 1, a)
        if rem or x < 1 or x == t:
            continue
        count += 1
        M = n * t + (m - n) * x
        K = abs(M - N)
        k = sf(n * t * (1 + a * x))
        h = isqrt(4 * N * k)
        assert h * h == 4 * N * k
        hits = {}
        for l in lower_factors(K):
            e = K * K // l
            if (e + l) % 2 or (e - l) % (2 * h):
                continue
            b, rem = divmod((e + l) // 2 - M - N, 2 * N * x)
            if rem or b < 1:
                continue
            abc = model(a, t, m, n, b)
            w = marks(abc, (t, x))
            if w:
                hits[b] = w
                found[abc].update(w)
        if check:
            direct = {b: w for b in range(1, check + 1) if (w := marks(model(a, t, m, n, b), (t, x)))}
            assert direct == {b: w for b, w in hits.items() if b <= check}, (job, x, hits, direct)
    return (count, found)

def run(amax, tmax, pmax, qmax, xmax, control, out):
    jobs = [(a, t, p, q, xmax, control) for a in range(1, amax + 1) for t in range(1, tmax + 1) for p in range(1, pmax + 1) for q in range(1, qmax + 1) if gcd(p, q) == 1]
    nc = 0
    found = defaultdict(dict)
    with ProcessPoolExecutor(max_workers=2) as pool:
        for c, models in pool.map(block, jobs, chunksize=4):
            nc += c
            for abc, rows in models.items():
                found[abc].update(rows)
    hist = Counter()
    maxb = 0
    with Path(out).open('w') as outfp:
        for abc, xs in sorted(found.items()):
            hist[len(xs)] += 1
            maxb = max(maxb, max(abc))
            print(json.dumps([abc, None, sorted(xs.items())], separators=(',', ':')), file=outfp)
            if len(xs) >= 6:
                print('SIX', abc, xs, flush=True)
    print('a,t,P,Q,x,control', amax, tmax, pmax, qmax, xmax, control, 'jobs', len(jobs), 'input pairs', nc, 'models', len(found), 'max coefficient', maxb, 'hist', dict(sorted(hist.items())), flush=True)
if __name__ == '__main__':
    run(*map(int, sys.argv[1:7]), sys.argv[7])
