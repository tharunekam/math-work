"""Independently verify the raw base, deleted triples and final symmetric link table."""
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from pathlib import Path

root = Path(__file__).resolve().parent
cases = json.loads((root / 'cases.json').read_text())
result = []
for case in cases:
    n, size, centre = (case[k] for k in ('order', 'edges', 'centre'))
    destinations = set(case['destinations'])
    word, links = case['source_word'], case['links']
    assert set(word) == {'0', '1'} and centre not in destinations
    triples = list(combinations(range(n), 3))
    old = {t for t, bit in zip(triples, word, strict=True) if bit == '1'}
    deleted = {t for t in old if centre in t and set(t) <= destinations | {centre}}
    assert sorted(deleted) == list(map(tuple, case['deleted']))
    edges = old - deleted
    assert len(edges) == size
    assert all(tuple(sorted((centre, i, j))) not in edges for i, j in combinations(destinations, 2))
    assert all(any(t not in old for t in combinations(q, 3)) for q in combinations(range(n), 4))
    assert len(links) == n and all(len(row) == n for row in links)
    for i, j, k in product(range(n), repeat=3):
        assert bool(links[i][j] & 1 << k) == (tuple(sorted((i, j, k))) in edges)
    result.append(dict(order=n, edges=size, marked=len(destinations), source_edges=len(old),
                       removed=len(deleted), centre=centre, destinations=sorted(destinations),
                       source_sha256=sha256(word.encode()).hexdigest()))
print(json.dumps(result, indent=2))
