"""Verify the exact minimum for the normalized 14-site active C6 shell."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from hashlib import sha256
import json


EDGES = [[0,1],[2,3],[0,4],[2,4],[0,5],[3,5],[1,6],[2,6],[1,7],[3,7],[8,12],[8,13],[9,11],[9,13],[10,11],[10,12],[0,12],[0,13],[1,9],[1,10],[2,9],[2,12],[3,10],[3,13],[4,8],[4,11],[5,8],[5,11],[6,8],[6,11],[7,8],[7,11]]
ADJ = [set() for _ in range(14)]
for left, right in EDGES:
    ADJ[left].add(right)
    ADJ[right].add(left)
BASE = ((1, -1, 0), (0, 0, 1), (0, 1, -2))
SIDES = ((1, -2, 0), (-1, 2, 0))
QUADRATIC = (0, 2, 0, -2, 1, 0)
LINEAR = ((1, -1, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0))


def weights(p, z):
    return (p,) * 4 + (z, p-z, p-z, z) + (1-p,) * 6


def affine(row, point):
    p, z = point
    return row[0] + row[1]*p + row[2]*z


def quadratic(row, point):
    p, z = point
    return (row[0] + p*(row[1] + row[3]*p + row[4]*z)
            + z*(row[2] + row[5]*z))


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b))


def half_polygon(side, residual, slack):
    lines = BASE + (SIDES[side], residual, slack)
    vertices = set()
    for (a, x, y), (b, u, v) in combinations(lines, 2):
        denominator = x*v - y*u
        if not denominator:
            continue
        point = (F(b*y - a*v, denominator), F(a*u - b*x, denominator))
        if all(affine(row, point) >= 0 for row in lines):
            vertices.add(point)
    return lines, tuple(sorted(vertices))


half_polygon = lru_cache(None)(half_polygon)


def nonnegative(row, lines, vertices):
    values = {point: quadratic(row, point) for point in vertices}
    if any(value < 0 for value in values.values()):
        return False
    for first, last in combinations(vertices, 2):
        dp, dz = (b-a for a, b in zip(first, last))
        curvature = dp*(row[3]*dp + row[4]*dz) + row[5]*dz*dz
        if curvature <= 0:
            continue
        slope = values[last] - values[first] - curvature
        if -2*curvature < slope < 0 and 4*curvature*values[first] < slope*slope:
            return False
    determinant = 4*row[3]*row[5] - row[4]*row[4]
    if row[3] > 0 and determinant > 0:
        point = (F(row[4]*row[2] - 2*row[5]*row[1], determinant),
                 F(row[4]*row[1] - 2*row[3]*row[2], determinant))
        if all(affine(line, point) >= 0 for line in lines) and quadratic(row, point) < 0:
            return False
    return True


@lru_cache(None)
def compare(side, residual, slack, coefficients):
    lines, vertices = half_polygon(side, residual, slack)
    return (int(nonnegative(difference(coefficients, QUADRATIC), lines, vertices))
            + 2*int(nonnegative(difference(coefficients, LINEAR[side]), lines, vertices)))


def coefficients(values):
    c, xp, xm, zp, zm, mixed = values
    assert (xp-xm) % 2 == (zp-zm) % 2 == 0
    b, d = (xp-xm)//2, (zp-zm)//2
    e, g = xp-c-b, zp-c-d
    return (c, b, d, e, mixed-c-b-d-e-g, g)


def main():
    probes = ((0,0), (1,0), (-1,0), (0,1), (0,-1), (1,1))
    capacities = [weights(*point) for point in probes]
    flip = (1,0,2,3,6,7,4,5,11,12,13,8,9,10)
    assert sorted(flip) == list(range(14))
    assert all((j in ADJ[i]) == (flip[j] in ADJ[flip[i]])
               for i, j in combinations(range(14), 2))
    for p, z in probes:
        w, other = weights(p,z), weights(p,p-z)
        assert all(w[i] == other[flip[i]] for i in range(14))
    counts = [0]*4
    upper = set()
    stream = sha256()
    witnesses = {(857, 10): 'quadratic', (2319, 9): 'left', (2311, 3): 'right'}
    for mask in range(1<<14):
        full = [i for i in range(14) if mask>>i & 1]
        inside = [(i,j) for i,j in EDGES if (mask>>i) & (mask>>j) & 1]
        remainders = [3-sum(w[i] for i in full) for w in capacities]
        base = [sum(w[i]*w[j] for i,j in inside) for w in capacities]
        residual = (remainders[0], remainders[1]-remainders[0], remainders[3]-remainders[0])
        for pivot in range(14):
            if mask>>pivot & 1:
                continue
            neighbors = [i for i in full if i in ADJ[pivot]]
            values = [b+r*sum(w[i] for i in neighbors)
                      for b, r, w in zip(base, remainders, capacities)]
            q = coefficients(values)
            slack_values = [w[pivot]-r for w,r in zip(capacities, remainders)]
            slack = (slack_values[0], slack_values[1]-slack_values[0], slack_values[3]-slack_values[0])
            for side in (0,1):
                lines, vertices = half_polygon(side, residual, slack)
                if not vertices:
                    continue
                result = compare(side, residual, slack, q)
                assert result != 0, (mask, pivot, side, q, residual, slack)
                counts[result] += 1
                stream.update((str((mask,pivot,side,residual,slack,q,result))+'\n').encode())
                name = witnesses.get((mask,pivot))
                if name:
                    target = QUADRATIC if name == 'quadratic' else LINEAR[side]
                    if q == target:
                        entire = half_polygon(side, (0,0,0), (0,0,0))[1]
                        if all(affine(row,v)>=0 for row in (residual,slack) for v in entire):
                            upper.add((name,side))
    assert counts == [0,13644,56,137508]
    assert upper == {('quadratic',0),('quadratic',1),('left',0),('right',1)}
    return dict(policy_assignments=14*2**13, nonempty_policy_side_rows=sum(counts),
                lower_checks_by_bitmask=counts, distinct_quadratic_comparisons=compare.cache_info().currsize,
                explicit_upper_masks_and_pivots=[[857,10],[2319,9],[2311,3]],
                reflection=list(flip), signed_rows_sha256=stream.hexdigest())


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
