"""Consolidate the exact two-seed searches and select a disjoint Pell extension."""
from collections import Counter
import gzip
import json
from math import isqrt, prod
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
models = {}
already = set()
for path in sys.argv[1:]:
    for line in gzip.open(here/path, 'rt'):
        row = json.loads(line)
        if 'abc' in row and row['status'] != 'completed':
            continue
        data = [(row['abc'], row['marks'])] if 'abc' in row else row['hits']
        for coeff, marks in data:
            coeff = tuple(coeff)
            if 'abc' in row:
                already.add(coeff)
            current = models.setdefault(coeff, {})
            for x, y in marks:
                assert y*y == prod(1 + k*x for k in coeff) and x > 0 and y > 0
                assert x not in current or current[x] == y
                current[x] = y
combined = Counter(map(len, models.values()))
selected = 0
with (here/'chord-projection-input.jsonl').open('w') as stream:
    for coeff, ys in sorted(models.items()):
        if coeff not in already and max(coeff) <= 10**12:
            print(json.dumps([coeff, sorted(ys.items())], separators=(',', ':')), file=stream)
            selected += 1
print(json.dumps({'combined': combined, 'models': len(models), 'selected': selected,
                  'selection': 'additional marked models with largest coefficient at most 10^12'}))
