"""Verify supplied rank-one color certificates without building their graphs."""
import hashlib
import itertools
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def canonical(v):
    return min(v, tuple(-x for x in v))


def dissociated(vectors):
    sums = [tuple(0 for _ in vectors[0])]
    for v in vectors:
        sums += [tuple(x + y for x, y in zip(w, v)) for w in sums]
    return len(sums) == len(set(sums))


def main():
    source = ROOT / 'strategy/rank_one_colors.json'
    supplied = json.loads(source.read_text())
    by_row = {tuple(item['row']): item for item in supplied}
    assert len(by_row) == len(supplied)
    expected = []
    certificate_results = []
    pairs_checked = 0
    for row in itertools.combinations_with_replacement(range(4), 5):
        if max(row) < 2 or math.gcd(*row) != 1 or sum(row) % 2:
            continue
        def project(v):
            return tuple(row[4] * v[i] - row[i] * v[4] for i in range(4))
        units = [project(tuple(int(i == j) for i in range(5))) for j in range(5)]
        if not dissociated(units):
            continue
        expected.append(row)
        item = by_row[row]
        blocked = {canonical(v) for v in units} | {(0, 0, 0, 0)}
        vertices = sorted({canonical(project(v))
                           for v in itertools.product((-1, 0, 1), repeat=5)
                           if sum(x != 0 for x in v) % 2} - blocked)
        assert vertices == [tuple(v) for v in item['vertices']]
        colors = item['colors']
        assert len(colors) == len(vertices)
        assert all(isinstance(c, int) and 0 <= c < 12 for c in colors)
        for i, j in itertools.combinations(range(len(vertices)), 2):
            if colors[i] != colors[j]:
                continue
            # A witness of incompatibility suffices; every four-subset is tried.
            assert any(dissociated([*four, vertices[i], vertices[j]])
                       for four in itertools.combinations(units, 4)), (row, i, j)
            pairs_checked += 1
        certificate_results.append({'row': row, 'vertices': len(vertices),
                                    'colors_used': len(set(colors))})
    assert set(expected) == set(by_row) and len(expected) == 18
    print(json.dumps({'complete_generator_patterns': 18,
                      'same_color_pairs_independently_excluded': pairs_checked,
                      'maximum_colors': max(x['colors_used'] for x in certificate_results),
                      'input_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                      'checker_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'whole_problem_solved': False, 'certificates': certificate_results}, indent=2))


if __name__ == '__main__':
    main()
