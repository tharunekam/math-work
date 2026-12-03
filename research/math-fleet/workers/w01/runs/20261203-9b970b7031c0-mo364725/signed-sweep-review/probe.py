"""Check every signing of a negative triangle with a three-edge open ear."""
from itertools import combinations, permutations, product
from math import prod

cycle = [(0, 1), (1, 2), (2, 0)]
ear = [(0, 3), (3, 4), (4, 2)]
vertices = range(5)
weights = [b for b in product((-1, 0, 1), repeat=5) if sum(b) % 2]


def tree_rows(edges, states):
    vertices_seen = {0}
    rows = []
    while len(vertices_seen) != 5:
        for x, y, sign in edges:
            if states[x] * sign != states[y] or (x in vertices_seen) == (y in vertices_seen):
                continue
            vertices_seen.update((x, y))
            row = [0] * 5
            row[x], row[y] = 1, -sign
            rows.append(row)
            break
        else:
            raise AssertionError('Disconnected satisfied subgraph')
    return rows


def determinant(rows):
    value = 0
    for perm in permutations(vertices):
        inversions = sum(perm[i] > perm[j] for i, j in combinations(vertices, 2))
        value += (-1)**inversions * prod(row[j] for row, j in zip(rows, perm))
    return value


def check():
    runs = checked_states = unit_rows = 0
    ear_cases = {True: 0, False: 0}
    for cyclic in product((-1, 1), repeat=3):
        if prod(cyclic) != -1:
            continue
        for extra in product((-1, 1), repeat=3):
            h = [1, cyclic[0], cyclic[0]*cyclic[1], extra[0], extra[0]*extra[1]]
            compatible = h[4]*extra[2] == h[2]
            ear_cases[compatible] += 1
            flips = [0, 3, 4, 1, 2] if compatible else [4, 3, 0, 1, 2]
            edges = [(*xy, sign) for xy, sign in zip(cycle+ear, cyclic+extra)]
            states = [h.copy()]
            for v in flips:
                h[v] *= -1
                states.append(h.copy())
            assert h == [-x for x in states[0]]
            rows = [tree_rows(edges, state) for state in states]
            for b in weights:
                i = next(i for i, state in enumerate(states) if abs(sum(x*y for x, y in zip(b, state))) == 1)
                assert abs(determinant(rows[i]+[list(b)])) == 1
                unit_rows += 1
            runs += 1
            checked_states += len(states)
    return {'negative_triangle_signings':4,'ear_signings_per_triangle':8,'graphs':runs,
            'compatible_ear_cases':ear_cases[True],'incompatible_ear_cases':ear_cases[False],
            'connected_satisfied_states':checked_states,'odd_rows_per_graph':len(weights),
            'verified_actual_unit_minors':unit_rows}


if __name__ == '__main__':
    import json
    print(json.dumps(check(),indent=2))
