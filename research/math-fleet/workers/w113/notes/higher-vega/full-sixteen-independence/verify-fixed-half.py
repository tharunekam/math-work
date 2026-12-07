from fractions import Fraction as F
from pathlib import Path
import json
from geometry import edge
data = json.loads(Path(__file__).with_name('fixed-half.json').read_bytes())
cap = F(*data['cap'])
h = [F(y,data['denominator']) for y in data['half']]
assert len(h) == 16 and all(x >= 0 for x in h) and sum(h) == F(1, 2)
assert set(map(int, data['guards'])) == {i for i, y in enumerate(h) if y}
for i, guard in data['guards'].items():
    i = int(i)
    costs = [(s, F(cost)) for s, cost in guard['costs']]
    offset = F(guard['offset'])
    for s, cost in costs:
        assert 0 < s < 1 << 16 and cost >= 0
        assert all(not edge(j, k) for j in range(16) for k in range(j) if (s >> j) & (s >> k) & 1)
    for j in range(16):
        assert offset-sum(cost for s,cost in costs if s >> j & 1) <= int(i == j)
    assert offset-cap*sum(cost for _, cost in costs) >= h[i]
energy = sum(h[j]*h[k] for j in range(16) for k in range(j) if edge(j,k))
assert energy == F(*data['cost']) < F(1, 50)
print('fixed half', h, 'unordered edge cost', energy)
