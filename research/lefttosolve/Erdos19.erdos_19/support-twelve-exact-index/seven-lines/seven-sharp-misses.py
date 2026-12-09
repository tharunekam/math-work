"""Verify the three sharp seven-block models on twelve points from the full archived layer."""
import itertools
import json
import sys
from collections import Counter
from pathlib import Path


def encode(points):
    return sum(1 << p for p in points)


def normal(omitted, carrier):
    tips = [(1, 2), (3, 4), (5, 6), (7, 8), (9, 10, 11)]
    pencil = [encode((0, *t)) for t in tips]
    first = encode(t[0] for j, t in enumerate(tips) if j != omitted)
    second = encode(t[int(j != carrier)] for j, t in enumerate(tips) if j != omitted)
    return pencil + [first, second]


def fingerprint(family):
    # Relabel the seven rows. For each ordering, the sorted column multiset
    # already quotients by all bijections of the twelve supported points.
    return min(tuple(sorted(sum(((row >> point) & 1) << j for j, row in enumerate(rows))
                            for point in range(13)))
               for rows in itertools.permutations(family))


def classify(family):
    assert len(family) == len(set(family)) == 7
    support = {p for row in family for p in range(13) if row >> p & 1}
    assert len(support) == 12
    pairs = list(itertools.combinations(family, 2))
    assert all((a & b).bit_count() <= 1 for a, b in pairs)
    assert sum(row.bit_count() * (row.bit_count() - 1) // 2 - 1 for row in family) <= 23
    misses = [(a, b) for a, b in pairs if not a & b]
    peels = [row for row in family if all(row in pair for pair in misses)]
    assert len(peels) == 1
    if len(misses) > 2:
        return len(misses), None
    assert len(misses) == 2
    hubs = [p for p in support if sum(row >> p & 1 for row in family) == 5]
    assert len(hubs) == 1
    pencil = [row for row in family if row >> hubs[0] & 1]
    other = [row for row in family if row not in pencil]
    assert len(other) == 2 and all(row.bit_count() == 4 for row in other)
    common = other[0] & other[1]
    assert common.bit_count() == 1
    [quad] = [row for row in pencil if row.bit_count() == 4]
    [omitted] = [row for row in pencil if all(row & b == 0 for b in other)]
    assert peels == [omitted]
    kind = 'omitted' if quad == omitted else 'carrier' if quad & common else 'other'
    return len(misses), kind


root = Path(__file__).resolve().parent
families = json.loads(Path(sys.argv[1]).read_bytes()) if len(sys.argv) > 1 else json.loads((root/'models-7.json').read_bytes())
models = {key: normal(omit, car) for key, omit, car in [('omitted',4,0), ('carrier',0,4), ('other',0,1)]}
keys = {label: fingerprint(fam) for label, fam in models.items()}
assert len(set(keys.values())) == 3
result = []
counts = Counter()
for fam in families:
    misses, kind = classify(fam)
    counts[misses] += 1
    if kind:
        assert fingerprint(fam) == keys[kind]
        result.append(dict(kind=kind, archived=fam, canonical=models[kind]))
assert sorted(x['kind'] for x in result) == sorted(models)
assert counts == {2:3, 3:14, 4:14, 5:10, 6:7}
print(json.dumps(dict(families=len(families), missingPairCounts=sorted(counts.items()), extremizers=result),indent=2))
