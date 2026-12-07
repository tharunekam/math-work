"""Check the endpoint and multiplicity bounds in actual integer-coordinate pencils."""
from collections import Counter
from itertools import combinations
from math import prod
import json


def multiply(z, w):
    x, y = z
    u, v = w
    return x * u - y * v, x * v + y * u


def exact_arc():
    # For each Gaussian prime z, all three choices have norm N(z)^2.
    factors = [(2, 1), (3, 2), (4, 1), (5, 2), (6, 1), (5, 4), (7, 2), (6, 5), (8, 3), (8, 5)]
    points = {(1, 0)}
    radius = prod(x*x + y*y for x, y in factors)
    for z in factors:
        x, y = z
        square = multiply(z, z)
        choices = [(x*x + y*y, 0), square, (square[0], -square[1])]
        points = {multiply(p, q) for p in points for q in choices}
    arc = sorted((x,y) for x,y in points if x > 0 and 0 < 8*y <= x)
    assert all(x*x+y*y == radius*radius for x,y in arc)
    return radius, arc


def dist2(x, y):
    return (x[0]-y[0])**2 + (x[1]-y[1])**2


def check(radius, arc, scalars, per_circle):
    diameter = 4 * radius
    origins = [(0,0), (diameter,0)]
    radii = {(c*radius)**2 for c in scalars}
    points = set(origins)
    for c in scalars:
        if c:
            # Include the axial direction as well as strict angular extremes.
            selected = [(radius, 0)] + [arc[i * len(arc) // per_circle] for i in range(per_circle)]
            for x,y in selected:
                points.update([(c*x,c*y), (diameter-c*x,c*y)])
    points = sorted(points)
    n, m = len(points), len(radii)
    k = 2*m
    assert all(any(dist2(o,u) in radii for o in origins) for u in points)
    freq = Counter(dist2(u,v) for u,v in combinations(points,2))
    assert max(freq) == diameter**2 and any(diameter**2 < 4*d and d < diameter**2 for d in freq)
    assert n >= max(2*(k+1)**2+1,(2+4*k*m)**2)
    largest = sorted(freq, reverse=True)[:k]
    outside = set(largest)-radii
    assert len(outside) >= m
    ends = set(origins)
    from fractions import Fraction
    for i, o in enumerate(origins):
        for r in radii:
            row = [u for u in points if u!=o and dist2(o,u)==r]
            def key(u):
                x, y = u[0]-o[0], u[1]-o[1]
                # Both determinant and dot change sign when the horizontal axis reverses.
                assert x != 0 and (x > 0) == (i == 0)
                return Fraction(y,x)
            ordered = sorted(row,key=key)
            assert len(set(map(key,ordered))) == len(row)
            ends.update(ordered[:k] + ordered[-k:])
    assert len(ends)<=2+4*m*k
    incidences = Counter()
    for u,v in combinations(points,2):
        d = dist2(u,v)
        if d in outside:
            assert u in ends and v in ends
            incidences[u,d]+=1
            incidences[v,d]+=1
    assert incidences and max(incidences.values()) <= 4*m
    assert all(1 <= freq[d] and 2*freq[d] <= len(ends)**2 <= n for d in outside)
    rare = sum(1 <= f <= n for f in freq.values())
    assert rare >= m
    return dict(radii=list(scalars),sites=n,distinct_lengths=len(freq),rare=rare,
                unordered_pairs=sum(freq.values()),top_nonpencil=len(outside),
                ordered_endpoints=len(ends),maximum_nonpencil_top_frequency=max(freq[d] for d in outside),
                largest_frequency=freq[largest[0]],threshold=max(2*(k+1)**2+1,(2+4*k*m)**2))


if __name__ == "__main__":
    r, arc = exact_arc()
    assert len(arc) >= 600
    cases=[check(r,arc,scalars,count) for scalars,count in [((4,),100),((3,4),300),((0,3),600)]]
    print(json.dumps(dict(integer_arc_radius=r,available_rays=len(arc),cases=cases),indent=2))
