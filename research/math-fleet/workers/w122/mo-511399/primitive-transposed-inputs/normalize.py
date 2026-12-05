"""Collect distinct integral inputs after expressing every coefficient triple primitively."""
import gzip
import json
import sys
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from pathlib import Path


def write_rows(path, rows):
    with path.open('w') as out:
        for row in rows:
            print(json.dumps(row, separators=(',', ':')), file=out)


def normalize(rows):
    models = defaultdict(set)
    incidences = Counter()
    for line in rows:
        x, a, b, c = map(int, line.split())
        value = (1 + a*x)*(1 + b*x)*(1 + c*x)
        if isqrt(value)**2 != value:
            continue
        g = gcd(a, b, c)
        curve = (a//g, b//g, c//g)
        new_x = g*x
        assert prod(1 + s*new_x for s in curve) == value
        models[curve].add(new_x)
        incidences['total'] += 1
        incidences['scaled'] += g > 1
    return models, incidences


def known_curves(root):
    completed = {}
    for path in [root/'prescribed'/'wide-complete.jsonl.gz',
                 root/'prescribed'/'projected.jsonl', root/'transpose'/'projected.jsonl']:
        opener = gzip.open if path.suffix == '.gz' else open
        with opener(path, 'rt') as rows:
            for line in rows:
                checked = json.loads(line)
                assert checked['status'] == 'completed'
                key = tuple(checked['abc'])
                completed[key] = int(checked['bound']), dict(checked['marks'])
    return completed


if __name__ == '__main__':
    folder = Path(__file__).resolve().parent
    known = known_curves(folder.parent)
    with gzip.open(folder/'grid.txt.gz', 'rt') as inp:
        models, incidences = normalize(inp)
    candidates = []
    for curve, marks in models.items():
        if curve in known:
            cutoff, checked = known[curve]
            assert all(x > cutoff or x in checked for x in marks), (curve, marks, known[curve])
        elif len(marks) >= 2:
            candidates.append((curve, sorted(marks)))
    candidates.sort(key=lambda row: (-len(row[1]), row[0]))
    write_rows(folder/'candidates.jsonl', candidates)
    print(json.dumps(dict(incidences=incidences, all_models=Counter(map(len,models.values())),
        fresh_models=Counter(len(marks) for _, marks in candidates)), indent=2))
