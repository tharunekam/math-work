"""Enumerate bounded-minimum-slope primitive normalizations on all recorded source root shapes."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import gzip, json, sys
from pell_fibers import factors

@lru_cache(maxsize=8192)
def factor(n):
    return factors(n)

def all_models(B, C, a):
    delta = C - B
    upper = (C * a - 1) // delta
    if upper - a <= 10000 or (C.bit_length() > 40 and upper-a <= 5000000):
        bs = range(a + 1, upper + 1)
    else:
        nums = {}
        for n, weight in ((B, 1), (C, 1), (a, 2)):
            for p, e in factor(n).items():
                nums[p] = nums.get(p, 0) + weight * e
        ds = [1]
        for p, e in nums.items():
            ds = [d * p ** i for d in ds for i in range(e + 1) if d * p ** i < B * a]
        bs = [(C * a - d) // delta for d in ds if (C * a - d) % delta == 0]
    for b in bs:
        if not a < b:
            continue
        D = C * a - delta * b
        c, r = divmod(B * a * b, D)
        if not r and b < c and (gcd(a, b, c) == 1):
            assert C * c * (b - a) == B * b * (c - a)
            yield (a, b, c)

def run(maxa, output, files):
    shapes = defaultdict(set)
    for file in files:
        for row in json.loads(Path(file).read_text()):
            e, f, g = sorted(map(Q, row['roots']))
            t = (f - e) / (g - e)
            for ratio in (t, 1 - t):
                shapes[ratio].add(row['id'])
    models = {}
    for ratio in sorted(shapes):
        for a in range(1, maxa + 1):
            for abc in all_models(ratio.numerator, ratio.denominator, a):
                assert abc not in models
                models[abc] = str(ratio)
    writer=gzip.open(output,'wt') if output.endswith('.gz') else Path(output).open('w')
    with writer:
        for abc in sorted(models): print(json.dumps([abc,models[abc],[]],separators=(',',':')),file=writer)

    Path(output + '.shapes').write_text(json.dumps({str(k): sorted(v) for k, v in shapes.items()}, sort_keys=True, separators=(',', ':')) + '\n')
    print('distinct oriented shapes', len(shapes), 'models', len(models), 'min slope bound', maxa, 'largest c', max((c for a, b, c in models)), flush=True)
if __name__ == '__main__':
    run(int(sys.argv[1]), sys.argv[2], sys.argv[3:])
