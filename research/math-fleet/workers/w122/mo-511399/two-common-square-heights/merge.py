"""Merge all guaranteed and scanned marks of the same normalized triple."""
import argparse
from collections import Counter
import gzip
from itertools import combinations
import json
from math import gcd, isqrt, prod


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('pairs')
    parser.add_argument('scan')
    parser.add_argument('out')
    parser.add_argument('--buckets', type=int, default=16)
    args = parser.parse_args()
    with gzip.open(args.pairs, 'rt') as handle:
        pairs = [json.loads(line) for line in handle]
    extras = {}
    with gzip.open(args.scan, 'rt') as handle:
        for line in handle:
            row = json.loads(line)
            for coeff, marks in row['more']:
                extras.setdefault(tuple(coeff), set()).update(x for x, _ in marks)
    profiles = Counter()
    count = raw = 0
    with open(args.out, 'w') as handle:
        for bucket in range(args.buckets):
            groups = {}
            for u, v, coeff in pairs:
                for a, b, c in combinations(coeff, 3):
                    g = gcd(a, gcd(b, c))
                    key = a // g, b // g, c // g
                    if hash(key) % args.buckets != bucket:
                        continue
                    raw += 1
                    groups.setdefault(key, set()).update((u * g, v * g))
            for coeff, marks in sorted(groups.items()):
                if coeff in extras:
                    marks.update(extras.pop(coeff))
                profiles[len(marks)] += 1
                count += 1
                if len(marks) < 3:
                    continue
                roots = []
                for x in sorted(marks):
                    y2 = prod(1 + a * x for a in coeff)
                    y = isqrt(y2)
                    assert y * y == y2
                    roots.append([x, y])
                line = json.dumps([coeff, roots], separators=(',', ':'))
                print(line, file=handle)
                if len(roots) >= 6:
                    print('SIX', line, flush=True)
    assert not extras
    print(json.dumps({'raw': raw, 'distinct': count, 'histogram': profiles}, sort_keys=True))


if __name__ == '__main__':
    main()
