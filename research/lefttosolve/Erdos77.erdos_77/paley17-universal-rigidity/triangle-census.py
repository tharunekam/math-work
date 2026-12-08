from collections import Counter
from itertools import combinations
import json

vertices = range(17)
squares = {x*x % 17 for x in range(1, 17)}
triangles = {
    sum(1 << v for v in triple)
    for triple in combinations(vertices, 3)
    if all((a-b) % 17 in squares for a, b in combinations(triple, 2))
}
orbit = {
    sum(1 << ((d*x+b) % 17) for x in (0, 1, 2))
    for d in squares for b in vertices
}
assert triangles == orbit and len(triangles) == 68
counts = Counter(
    mask.bit_count() for mask in range(1 << 17)
    if not any((mask & triangle) == triangle for triangle in triangles)
)
assert max(counts) == 8 and counts[8] == 51
print(json.dumps(dict(triangles=len(triangles), triangle_free=dict(sorted(counts.items()))),indent=2))
