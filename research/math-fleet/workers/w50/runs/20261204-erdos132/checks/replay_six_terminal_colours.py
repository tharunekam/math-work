"""Replay all colourings of the fifteen unoriented edges, independently of Lean."""
from itertools import combinations
import json


sites = range(6)
edges = tuple(combinations(sites, 2))
triangles = tuple(combinations(sites, 3))
counts = [[0, 0, 0, 0] for _ in range(32)]
minimum = len(triangles)
for mask in range(1 << len(edges)):
    colour = [[None] * 6 for _ in sites]
    for bit, (a, b) in enumerate(edges):
        colour[a][b] = colour[b][a] = (mask >> bit) & 1
    failures = missing = occupied = 0
    for triangle in triangles:
        a, b, c = triangle
        r = colour[a][b]
        if colour[a][c] != r or colour[b][c] != r:
            continue
        outsiders = set(sites).difference(triangle)
        misses = any(all(colour[x][i] != r for i in triangle) for x in outsiders)
        uses_all = all(any(colour[i][x] == r for x in outsiders) for i in triangle)
        missing += misses
        occupied += uses_all
        failures += misses or uses_all
    row = counts[mask % 32]
    row[0] += 1
    row[1] += failures > 0
    row[2] += missing > 0
    row[3] += occupied > 0
    minimum = min(minimum, failures)
assert all(row[0] == row[1] == 1024 for row in counts)
print(json.dumps(dict(assignments=32768, star_partitions=counts,
                      min_violations=minimum, all=True), indent=2))
