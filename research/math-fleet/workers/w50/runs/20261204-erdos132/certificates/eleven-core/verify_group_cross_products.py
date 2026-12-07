import json
from itertools import combinations
from pathlib import Path

folder = Path(__file__).resolve().parent
charts = json.loads((folder / 'four-coefficient-spokes.json').read_text())
stats = {'fields': 0, 'nonzero_denominators': 0, 'separated_pairs': 0}
for chart in charts:
    modulus = chart['modulus']
    d = len(modulus)

    def multiply(left, right):
        result = [0] * (2 * d - 1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                result[i+j] += a * b
        for power in range(2*d-2, d-1, -1):
            for j, coefficient in enumerate(modulus):
                result[power-d+j] -= result[power] * coefficient
        return result[:d]

    stats['fields'] += 1
    groups = chart['groups']
    for group in groups:
        assert len(group['denominator']) == d and any(group['denominator'])
        stats['nonzero_denominators'] += 1
    for u, v in combinations(groups, 2):
        a = multiply(u['numerator'], v['denominator'])
        b = multiply(v['numerator'], u['denominator'])
        assert a != b, (chart['id'], chart['index'], u, v)
        stats['separated_pairs'] += 1

assert stats == {'fields': 159, 'nonzero_denominators': 330, 'separated_pairs': 312}
print(json.dumps(stats))
