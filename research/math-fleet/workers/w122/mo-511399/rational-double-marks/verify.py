"""Enumerate all positive integral points with a square monic branch factor."""
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
from zipfile import ZipFile
import json


def divisors(factorization):
    values = [1]
    for p, exponent in factorization:
        values = [v * p**j for v in values for j in range(exponent + 1)]
    return values


def classify(abc, primes):
    a, b, c = abc
    scale = a*b*c
    roots = sorted((-a*b, -a*c, -b*c))
    found = {}
    for i, j in combinations(range(3), 2):
        gap = roots[j] - roots[i]
        residual = gap
        factors = []
        for p in primes:
            k = 0
            while residual % p == 0:
                residual //= p
                k += 1
            if k:
                factors.append((p, k))
        assert residual == 1
        for h in divisors([(p, 1) for p, _ in factors]):
            shifted = [(p, k - int(h % p == 0)) for p, k in factors]
            for left in divisors(shifted):
                right = gap // (h * left)
                if left > right or (right-left) % 2:
                    continue
                X = roots[j] + h*((right-left)//2)**2
                if X <= 0 or X % scale:
                    continue
                d = [X-r for r in roots]
                square = [j for j, value in enumerate(d) if isqrt(value)**2 == value]
                m = prod(d)
                if not square or isqrt(m)**2 != m:
                    continue
                x = X // scale
                value = prod(1+s*x for s in abc)
                y = isqrt(value)
                assert y*y == value
                found[x] = [str(x), str(y), square]
    return [found[x] for x in sorted(found)]


def main():
    here = Path(__file__).resolve().parent
    with ZipFile(here.parent / 'marked-curve-ranks' / 'rank-ledgers.zip') as source:
        data = [json.loads(s) for s in source.read('all-rank-full.jsonl').splitlines()]
    rows = []
    for r in data:
        points = classify(r['abc'], r['primes'])
        if points:
            rows.append([r['abc'], points])
    assert rows == json.loads((here / 'positive.json').read_text())
    assert len(data) == 381 and len(rows) == 55 and all(len(r[1]) == 1 for r in rows)
    doubles = [(abc, x, y) for abc, points in rows for x, y, sq in points if len(sq) == 3]
    assert doubles == [([1,36,1225], '8', '5049')]
    print('326 empty curves, 55 singletons, one positive integral rational double.')


if __name__ == '__main__':
    main()
