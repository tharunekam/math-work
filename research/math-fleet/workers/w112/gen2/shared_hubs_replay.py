"""Check signed sheets with arbitrarily many hub-only donor intersections."""
from collections import deque
from math import comb
import json
from onepoint_replay import determinant
from spare_sheet_construction import add_cycle, boundary, inc


def protected_tree(cells, first_loan, hubs, apex):
    graph = [[] for _ in cells]
    for row, hits in inc(cells).items():
        if (not any(v >= first_loan for v in row) or apex in row
                or sum(v not in hubs for v in row) < 2):
            continue
        assert len(hits) == 2
        (left, a), (right, b) = hits
        graph[left].append((right, -a * b, row))
        graph[right].append((left, -a * b, row))
    orient = {0: 1}
    todo = deque([0])
    pivots = []
    while todo:
        left = todo.popleft()
        for right, sign, row in graph[left]:
            if right not in orient:
                orient[right] = sign * orient[left]
                pivots.append(row)
                todo.append(right)
            assert orient[right] == sign * orient[left]
    assert len(orient) == len(cells)
    return pivots


def verify(n):
    side = n + 1
    w = side ** 2
    apex = w - 1
    rows = [tuple(i * side + j for j in range(side)) for i in range(side)]
    cols = list(zip(*rows))
    ordinary_old = set(rows[0][:3]) | set(cols[0][:3])
    hubs = set(range(w)) - ordinary_old
    assert apex in hubs and len(hubs) > n - 1
    loan = w
    target = []
    pivots = []
    old = rows + cols
    for group in (rows, cols):
        for face in group:
            choices = [r for r, _ in boundary(face) if apex not in r]
            pivots.append(choices[0])
            target.append(face)
        choices = [r for r, _ in boundary(group[0]) if apex not in r]
        u, v = choices[1:3]
        assert min(len(set(r) - hubs) for r in (u, v)) >= 2
        pivots.extend([u, v])
        u = tuple(sorted((*u, apex)))
        v = tuple(sorted((*v, apex)))
        for word in ([(u, 1)] * 2 + [(v, -1)], [(u, -1)] * 3 + [(v, 1)] * 2):
            cells, _, loan = add_cycle(n, w, word, loan)
            target.extend(cells)
            pivots.extend(protected_tree(cells, w, hubs, apex))
    assert len(pivots) == len(set(pivots)) == len(set(target)) == len(target)
    table = inc(target)
    square = [[dict(table[r]).get(j, 0) for j in range(len(target))] for r in pivots]
    det = determinant(square)
    assert abs(det) == 1
    common = sorted(hubs - {apex})[:n-1]
    donors = [tuple(sorted([apex, v, *common])) for v in range(w, loan)]
    donor_rows = [tuple(v for v in f if v != apex) for f in donors]
    assert all(len(set(r) - hubs) == 1 and r not in pivots for r in donor_rows)
    assert len(set(donor_rows)) == len(donors)
    assert set().union(*map(set, old + donors)) == set(range(loan))
    return dict(dimension=n, vertices=loan, hubs=len(hubs), old_top=len(old+donors),
                donor_common_hubs=1+len(common), number_of_donors=len(donors),
                protected_square=len(target), determinant=det,
                occupied_all_vertices=True, completed_top_count=comb(loan-1,n))


if __name__ == "__main__":
    print(json.dumps([verify(n) for n in (2, 3, 4)], indent=2))
