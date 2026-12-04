"""Recompute the finite spectra used in the 11--14 point argument, using integers."""
from collections import Counter
from itertools import combinations

def q(x, y):
    return x*x+x*y+y*y

def spectrum(points):
    result = Counter(q(x-z, y-w) for (x,y),(z,w) in combinations(points, 2))
    assert sum(result.values()) == len(points)*(len(points)-1)//2
    return tuple(sorted(result.items()))

# Rows of lengths 3,4,3,2 in a triangular grid, equivalent to Wei Fig. 1(a).
u = {(x,y) for x in range(5) for y in range(5-x)} - {(0,0),(4,0),(0,4)}
assert len(u) == 12
print("U:", spectrum(u))
deletions = Counter(spectrum(u-{p}) for p in u)
for s, k in sorted(deletions.items()):
    print("U minus one vertex:", k, "deletions with spectrum", s)
    assert dict(s)[4] == 10 and dict(s)[9] in (2,3)
    assert max(dict(s).values()) > 13

# Inner and outer crossing vertices of a regular hexagram, together with its center.
h = {(x,y) for x in range(-2,3) for y in range(-2,3) if q(x,y) in (0,1,3)}
assert len(h) == 13
print("hexagram and center:", spectrum(h))
s = dict(spectrum(h))
assert sum(1 <= m <= 13 for m in s.values()) >= 2 and max(s.values()) > 15

# R12 with center. At radius one, spokes share the length of a step-two chord.
dodecagon = Counter(min(j-i,12-(j-i)) for i,j in combinations(range(12),2))
dodecagon[2] += 12
print("R12 plus center (chord step, count):", tuple(sorted(dodecagon.items())))
assert sum(dodecagon.values()) == 78 and max(dodecagon.values()) > 15
assert sum(v<=13 for v in dodecagon.values()) == 5
