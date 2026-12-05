"""Verify every face and certify uniqueness of the distinguished axis by alternating paths."""
from collections import deque
from itertools import combinations
import json

from paired_star_obstruction import quadratic


def maximum_matching(adjacency, evens):
    """Hopcroft–Karp; the final cover certificate below also checks maximal cardinality."""
    mate = {}
    while True:
        distance = {x: 0 for x in evens if x not in mate}
        queue = deque(distance)
        while queue:
            x = queue.popleft()
            for y in adjacency[x]:
                z = mate.get(y)
                if z is not None and z not in distance:
                    distance[z] = distance[x] + 1
                    queue.append(z)

        def augment(x):
            for y in adjacency[x]:
                z = mate.get(y)
                if z is None or (distance.get(z) == distance[x] + 1 and augment(z)):
                    mate[x], mate[y] = y, x
                    return True
            distance.pop(x, None)
            return False

        if not sum(augment(x) for x in list(evens) if x not in mate):
            return mate


def forced(adjacency, mate, starts):
    """Propagate membership of a maximum independent set from unmatched sites."""
    value = {x: True for x in starts}
    queue = deque(starts)
    while queue:
        x = queue.popleft()
        neighbors = adjacency[x] if value[x] else [mate[x]]
        for y in neighbors:
            if y in value:
                assert value[y] != value[x]
            else:
                value[y] = not value[x]
                queue.append(y)
    return value


def verify(m):
    count = 1 << m
    q = [quadratic(x,m//2) for x in range(count)]
    defects = {0,22}
    assert all(q[x] == 0 for x in defects)
    lower = []
    upper = []
    for x in range(count):
        baseline = sum((q[x] ^ q[x ^ (1 << i)]) << i for i in range(m))
        trimmed = sum(baseline & (1 << i) for i in range(m)
                      if x not in defects and x ^ (1 << i) not in defects)
        for side, rows in enumerate((lower,upper)):
            pair = 2*side+q[x]
            direction = 2*pair + (baseline >> (2*pair) & 1)
            rows.append(trimmed | (1 << direction))
    transverse = [q[x] == 1 or x in defects for x in range(count)]
    rows = [((1 << m) if transverse[x] else 0) | side[x]
            for side in (lower,upper) for x in range(count)]
    for x, row in enumerate(rows):
        assert all(not ((row ^ rows[x ^ (1 << i)]) & (1 << i)) for i in range(m+1))
    empty = [0,0]
    for i,j in combinations(range(m+1),2):
        for x in range(2*count):
            if x & ((1 << i) | (1 << j)):
                continue
            sides = [rows[x] >> i & 1, rows[x] >> j & 1, rows[x ^ (1 << i)] >> j & 1,
                     rows[x ^ (1 << j)] >> i & 1]
            assert not all(sides)
            empty[j==m] += not any(sides)
    assert empty[1] == (m-4)*(count//8-1)
    assert sum(x.bit_count() for x in rows)//2 == (m+1)*count//2+count-2*m+2
    adjacency = [[x ^ (1 << i) for i in range(m) if lower[x] & upper[x] & (1 << i)]
                 for x in range(count)]
    evens = [x for x in range(count) if x.bit_count()%2 == 0]
    mate = maximum_matching(adjacency,evens)
    assert all(mate[y] == x and y in adjacency[x] for x,y in mate.items())
    assert all(not transverse[x] or not transverse[y] for x in range(count) for y in adjacency[x])
    assert len(mate)//2 == count - sum(transverse)
    values = forced(adjacency, mate, [x for x in range(count) if x not in mate])
    assert len(values) == count and all(values[x] == transverse[x] for x in values)
    return dict(dimension=m+1, unique_axis_size=sum(transverse), matched_site_pairs=len(mate)//2,
                sites_forced_by_matching=len(values), axis_empty_faces=empty[1],
                axis_total_faces=m*count//2, other_empty_faces=empty[0],
                edges=sum(v.bit_count() for v in rows)//2, total_edges=(m+1)*count)


if __name__ == '__main__':
    print(json.dumps([verify(m) for m in (8,10,12)], indent=2, sort_keys=True))
