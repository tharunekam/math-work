"""Verify the eight-value additive classification from active-coordinate minors."""
from functools import cache
from itertools import combinations, accumulate
from math import gcd
from random import Random
import json

N = 8
positions = tuple(range(N))


def quartic_normals():
    by_support = {}
    for i, j, k, l in combinations(positions, 4):
        # Sorted values enforce one of the two increasing patterns.
        rows = []
        for plus, minus in [((i, l), (j, k)), ((i, j, k), (l,))]:
            row = tuple(sum(h >= a for h in plus) - sum(h >= a for h in minus)
                        for a in positions)
            rows.append(row)
        by_support[(i, j, k, l)] = rows
    return by_support


@cache
def minor(rows, columns):
    if not rows:
        return 1
    row = rows[-1]
    sign = (-1) ** (len(columns) - 1)
    result = 0
    for k, column in enumerate(columns):
        if row[column]:
            rest = columns[:k] + columns[k+1:]
            result += sign * row[column] * minor(rows[:-1], rest)
        sign = -sign
    return result


def rays_for(rows):
    # Pin 7-r independent coordinates to zero, then take the signed maximal
    # minors of the remaining r by r+1 matrix. This finds every extreme ray.
    rays = set()
    for I in combinations(positions, len(rows) + 1):
        vector = [0]*N
        for place, i in enumerate(I):
            vector[i] = (-1)**place * minor(rows, I[:place] + I[place+1:])
        g = gcd(*vector)
        if g and (min(vector) >= 0 or max(vector) <= 0):
            rays.add(tuple(abs(v)//g for v in vector))
    return tuple(sorted(rays))


def check():
    normals = quartic_normals()
    groups = [sum((normals[q] for q in combinations(five, 4)), [])
              for five in combinations(positions, 5)]
    # Use a different, deterministic tie-break from the gap-clipping checker.
    Random(963).shuffle(groups)
    seen = set()
    result = {'states': 0, 'dissociated': 0, 'branches': 0, 'fixed_complete': []}

    def visit(rows):
        rays = rays_for(rows)
        if not all(any(ray[i] for ray in rays) for i in positions) or rays in seen:
            return
        seen.add(rays)
        result['states'] += 1

        @cache
        def behavior(h):
            signs = {sum(a*b for a,b in zip(ray,h)) for ray in rays}
            if signs == {0}:
                return 'always'
            if min(signs) < 0 < max(signs):
                return 'sometimes'
            return 'never'

        available = []
        for group in groups:
            if any(behavior(h) == 'always' for h in group):
                continue
            choices = [h for h in group if behavior(h) == 'sometimes']
            if not choices:
                result['dissociated'] += 1
                return
            available.append(choices)
        if not available:
            assert len(rays) == 1
            sequence = list(accumulate(rays[0]))
            result['fixed_complete'].append(sequence)
            assert len({value % 2 for value in sequence}) > 1
            return
        result['branches'] += 1
        for h in min(available, key=len):
            visit(rows + (h,))

    visit(())
    assert result['fixed_complete'] == [[1,2,3,4,5,6,8,9]]
    return result


if __name__ == '__main__':
    print(json.dumps(check()))
