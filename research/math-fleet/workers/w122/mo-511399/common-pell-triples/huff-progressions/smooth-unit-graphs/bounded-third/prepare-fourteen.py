import math, sys, json
from collections import defaultdict, Counter
from pathlib import Path
from functools import lru_cache
from sympy import factorint
from sympy.ntheory.residue_ntheory import sqrt_mod

def divisor_data(n):
    fs = factorint(n)
    ds = [1]
    for p, e in fs.items():
        ds = [j * int(p) ** i for j in ds for i in range(e + 1)]
    return ds
divisor_data = lru_cache(None)(divisor_data)

def prepare(n, C, need):
    ps = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53][:n]
    pp = json.load(open(f'unit-pair-pools-{n}.json'))
    rows = 0
    count = 0
    regions = 0
    out = open(f'unit-third-any-{n}-{C}-{need}.txt', 'w')
    for A, B, hs in pp:
        G = defaultdict(list)
        classes = {}
        for h in hs:
            q = (1 + A * h) * (1 + B * h)
            D = 1
            for p in ps:
                k = 0
                while q % p == 0:
                    q //= p
                    k += 1
                if k % 2:
                    D *= p
            assert math.isqrt(q) ** 2 == q
            classes[h] = D
            for g in divisor_data(h):
                G[g].append(h)
        for g, heights in G.items():
            if len(heights) < need or g * B > C:
                continue
            possible = []
            for h in heights:
                t = h // g
                d = classes[h]
                if d > C * t + 1:
                    continue
                low = 0
                high = math.isqrt((C * t + 1) // d)
                if low >= high:
                    continue
                rs = [int(x) for x in sqrt_mod(pow(d, -1, t), t, all_roots=True)] if t > 1 else [0]
                poss = [(r, low + 1 + (r - low - 1) % t, high) for r in rs if low + 1 + (r - low - 1) % t <= high]
                if poss:
                    possible.append((sum(((hi - lo) // t + 1 for _, lo, hi in poss)), h, t, d, poss))
            if len(possible) < need:
                continue
            possible.sort()
            regions += 1
            rs0 = 0
            out.write(f'{A} {B} {g} {len(possible)} {need}\n')
            for i, (cost, h, t, D, intervals) in enumerate(possible):
                active = i <= len(possible) - need
                out.write(f'{h} {t} {D} {(len(intervals) if active else 0)}\n')
                if active:
                    rs0 += cost
                    for _, lo, hi in intervals:
                        out.write(f'{lo} {hi}\n')
            rows += len(possible)
            count += rs0
    out.close()
    print(n, C, need, regions, rows, count, flush=True)
if __name__ == '__main__':
    prepare(*map(int, sys.argv[1:]))
