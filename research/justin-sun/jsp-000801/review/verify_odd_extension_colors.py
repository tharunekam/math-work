"""Check the 41 coloring certificates by independently reconstructed edges.

No producer import or graph optimizer. All spans are computed from literal
subset sums of dissociated four-subsets of the thirteen-positive example.
"""
from itertools import combinations
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
BODY = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15)


def subset_sums(values):
    return [sum(v for j, v in enumerate(values) if mask >> j & 1)
            for mask in range(1 << len(values))]


def main():
    path = ROOT / 'theory/extremal4/colorings.json'
    data = json.loads(path.read_text())
    spans = []
    for four in combinations(BODY, 4):
        sums = subset_sums(four)
        if len(set(sums)) == 16:
            spans.append({a - b for a in sums for b in sums})
    assert len(spans) == 301
    assert max(abs(x) for span in spans for x in span) == 49
    anchor_sums = subset_sums((1, 2, 4, 8))
    assert {a - b for a in anchor_sums for b in anchor_sums} == set(range(-15, 16))
    assert data['bound'] == 12
    assert len(data['cases']) == 41
    assert {case['twice_ratio'] for case in data['cases']} == {None, *range(1, 80, 2)}
    results = []
    for case in data['cases']:
        n = case['twice_ratio']
        if n is None:
            domain = set(range(-15, 16))
            anchor = 0

            def edge(a, b):
                return all(a - b in span for span in spans)
        else:
            assert n % 2 == 1 and 0 < n < 80
            domain = {abs(n + 2 * z) for z in range(-15, 16)
                      if abs(n + 2 * z) >= n}
            anchor = n

            def edge(a, b):
                assert (a - b) % 2 == 0 and (a + b) % 2 == 0
                return all((a - b) // 2 in span or (a + b) // 2 in span
                           for span in spans)
        vertices = {anchor} | {v for v in domain if v != anchor and edge(anchor, v)}
        assert len(case['labels']) == len(set(case['labels']))
        assert set(case['labels']) == vertices
        assert len(case['labels']) == len(case['colors'])
        colors = dict(zip(case['labels'], case['colors']))
        assert all(isinstance(c, int) and 0 <= c < 12 for c in colors.values())
        checked_edges = 0
        for a, b in combinations(sorted(vertices), 2):
            if edge(a, b):
                assert colors[a] != colors[b], (n, a, b)
                checked_edges += 1
        results.append({'twice_ratio': n, 'vertices': len(vertices),
                        'edges_checked': checked_edges, 'colors': len(set(colors.values()))})
    result = {'maximum_odd_extensions': 12, 'graphs_checked': len(results),
              'four_bases': len(spans), 'maximum_span_value': 49,
              'every_coloring_valid': True,
              'sources': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in [Path(__file__), path]},
              'whole_problem_solved': False, 'results': results}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
