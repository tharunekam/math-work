"""Reconstruct all 15 labelled squared distances over Z[sqrt(3)], without floating point."""
from itertools import combinations
import json

points = {
    "A": ((0,0),(0,0)), "B": ((2,0),(0,0)), "C": ((0,0),(2,0)),
    "D": ((2,0),(2,0)), "Y": ((1,0),(0,1)), "Z": ((0,1),(1,0)),
}

def difference_square(left, right):
    a, b = left[0]-right[0], left[1]-right[1]
    return (a*a+3*b*b, 2*a*b)

rows = []
frequencies = {}
for i, j in combinations(points, 2):
    sx, sy = [difference_square(x,y) for x,y in zip(points[i],points[j])]
    value = [sx[0]+sy[0], sx[1]+sy[1]]
    rows.append([i+j, value])
    key = ",".join(map(str, value))
    frequencies[key] = frequencies.get(key, 0) + 1
assert frequencies == {"4,0": 8, "8,0": 2, "8,-4": 5}
print(json.dumps(dict(basis="[u,v] represents (u+v sqrt(3))/4 for squared distances",
                      edges=rows, frequencies=frequencies), indent=2))
