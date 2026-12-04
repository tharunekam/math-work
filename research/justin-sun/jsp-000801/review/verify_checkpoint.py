"""Independent arithmetic and small-oracle review of the research checkpoint."""
from collections import Counter
import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path
import platform

ROOT = Path(__file__).resolve().parents[1]


def determinant(a):
    """Integer Bareiss elimination, independent of the Leibniz enumerator."""
    a = [list(row) for row in a]
    previous = 1
    sign = 1
    for k in range(len(a) - 1):
        p = next((p for p in range(k, len(a)) if a[p][k]), None)
        if p is None:
            return 0
        if p != k:
            a[p], a[k] = a[k], a[p]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                numerator = a[i][j] * pivot - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def direct_dissociated(values):
    sums = [sum(values[i] for i in range(len(values)) if bits >> i & 1)
            for bits in range(1 << len(values))]
    return len(set(sums)) == len(sums)


def main():
    histogram = Counter()
    for bits in range(1 << 16):
        matrix = [[1] * 5] + [[1] + [1 - 2 * (bits >> (4 * i + j) & 1)
                                    for j in range(4)] for i in range(4)]
        histogram[determinant(matrix)] += 1
    original = json.loads((ROOT / 'theory/determinant-certificate.json').read_text())
    assert {str(k): v for k, v in histogram.items()} == original['determinant_histogram']

    # Use both signs of every ternary vector, unlike the source enumerator.
    # Each antipodal score appears exactly twice, so every other entry suffices.
    vectors = [v for v in itertools.product(range(-1, 2), repeat=5) if any(v)]
    row_results = {}
    for label, terms, primitive, odd in [('general', 6, True, False),
                                        ('odd', 6, True, True),
                                        ('gap', 2, False, False)]:
        directions = [v for v in vectors if not odd or sum(x != 0 for x in v) % 2]
        accepted = []
        for row in itertools.product(range(terms + 1), repeat=5):
            if list(row) != sorted(row) or (primitive and math.gcd(*row) != 1):
                continue
            scores = sorted((abs(sum(x * y for x, y in zip(row, v)))
                             for v in directions), reverse=True)
            squared = sum(x * x for x in row)
            if squared <= sum(scores[:2 * terms:2]):
                accepted.append((squared, row))
        row_results[label] = {'maximum_squared_norm': max(x[0] for x in accepted),
                              'admitted': len(accepted)}
    assert [row_results[k]['maximum_squared_norm'] for k in ('general', 'odd', 'gap')] == [120, 98, 17]

    spec = importlib.util.spec_from_file_location('cegis', ROOT / 'search/cegis.py')
    engine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(engine)
    oracle_cases = 0
    for values in [(1, 2, 3, 4, 5, 6, 7, 8), (1, 3, 5, 7, 9, 11, 15, 17),
                   (2, 5, 11, 23, 47, 95, 191), (1, 4, 6, 9, 12, 14, 18, 23)]:
        for size in (2, 3, 4, 5, 6):
            expected = {indices for indices in itertools.combinations(range(len(values)), size)
                        if direct_dissociated([values[i] for i in indices])}
            actual = set(engine.witnesses(values, size))
            reversed_actual = set(engine.witnesses(values, size, list(reversed(range(len(values))))))
            assert expected == actual == reversed_actual
            oracle_cases += 1
    relation_cases = 0
    for size in (4, 5, 6):
        patterns = engine.relation_patterns(size)
        for values in itertools.combinations(range(1, 12), size):
            relation_exists = any(sum(c * x for c, x in zip(row, values)) == 0 for row in patterns)
            assert relation_exists == (not direct_dissociated(values))
            relation_cases += 1
    result = {'python': platform.python_version(), 'z3': engine.z3.get_version_string(),
              'independent_normalized_sign_determinants': sum(histogram.values()),
              'determinant_histogram_matches': True, 'row_bounds': row_results,
              'small_oracle_cases': oracle_cases, 'relation_pattern_cases': relation_cases,
              'whole_problem_solved': False,
              'source_sha256': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                for p in [Path(__file__), ROOT / 'search/cegis.py',
                                          ROOT / 'theory/finite_height.md', ROOT / 'theory/row_norm_refinement.md']}}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
