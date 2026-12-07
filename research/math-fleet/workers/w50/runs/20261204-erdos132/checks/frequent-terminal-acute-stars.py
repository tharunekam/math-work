"""Replay the frequent terminal whose every common-center neighbor chord is shorter."""
from collections import Counter
from itertools import combinations, product
import json

points = [(x + t, y) for t in (0,65) for x,y in product(range(9),range(38))]
def squared(x,y):
    return sum((a-b)**2 for a,b in zip(x,y))

counts = Counter()
neighbors = {p: [] for p in points}
for a,b in combinations(points,2):
    d = squared(a,b)
    counts[d] += 1
    if d == 65**2:
        neighbors[a].append(b)
        neighbors[b].append(a)

data = {
    'sites':len(points), 'length':65, 'unordered_occurrences':counts[65**2],
    'terminal':4*65**2 not in counts, 'squared_diameter':max(counts),
    'maximum_squared_chord_of_any_65_star':max(
        squared(a,b) for endpoints in neighbors.values() for a,b in combinations(endpoints,2)),
    'realized_lengths':len(counts), 'rare':sum(c <= len(points) for c in counts.values())
}
assert data['sites'] < data['unordered_occurrences']
assert data['terminal'] and data['maximum_squared_chord_of_any_65_star'] < 65**2
print(json.dumps(data,indent=2))
