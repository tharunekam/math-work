"""Rebuild the 52 finite SAT instances in the census-independent 28-edge check.

Run with Python 3.11 or later, an output directory, and optional
--case NAME. The finite maps file is data: every one of its rows supplies the
clause that this candidate vertex four-colouring has a monochromatic edge.
"""
import argparse
import gzip
import hashlib
import json
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

class IDPool:
    def __init__(self):
        self.top = 0
        self.names = {}

    def id(self, name=None):
        if name is not None and name in self.names:
            return self.names[name]
        self.top += 1
        if name is not None:
            self.names[name] = self.top
        return self.top


class CNF(list):
    def to_file(self, name):
        nv = max((abs(x) for row in self for x in row), default=0)
        with Path(name).open('w') as out:
            out.write(f'p cnf {nv} {len(self)}\n')
            for row in self:
                out.write(' '.join(map(str, row)) + ' 0\n')


def bounded(clauses, pool, literals, limit, lower):
    if lower:
        if limit == 1:
            clauses.append(literals)
            return
        if limit == len(literals):
            clauses.extend([[x] for x in literals])
            return
        literals, limit = [-x for x in literals], len(literals) - limit
    if limit == len(literals) - 1:
        clauses.append([-x for x in literals])
        return
    if limit == 0:
        clauses.extend([[-x] for x in literals])
        return
    thresholds = {}

    def threshold(level, column):
        # At least `level` input literals among the first level+column−1 are true.
        index = (level, column)
        if index not in thresholds:
            thresholds[index] = pool.id()
        return thresholds[index]

    for j in range(len(literals) - limit):
        clauses.append([-literals[j], threshold(1, j + 1)])
        for r in range(1, limit):
            prefix = threshold(r, j + 1)
            if j < len(literals) - limit - 1:
                clauses.append([-prefix, threshold(r, j + 2)])
            clauses.append([-literals[j + r], -prefix, threshold(r + 1, j + 1)])
        reached = threshold(limit, j + 1)
        if j < len(literals) - limit - 1:
            clauses.append([-reached, threshold(limit, j + 2)])
        clauses.append([-literals[j + limit], -reached])


def shapes():
    yield 'n10-any', 10, ()
    for n in (11, 12, 13):
        for sizes in combinations_with_replacement(range(1, n - 3), 4):
            if sum(sizes) != n - 1:
                continue
            for counts in product(*(range(1, s + 1) for s in sizes)):
                if sum(counts) > 56 // n:
                    continue
                groups = tuple(zip(sizes, counts))
                if groups != tuple(sorted(groups)):
                    continue
                name = f'n{n}-' + '-'.join(f'{s}x{b}' for s, b in groups)
                yield name, n, groups


def enforce_count(cnf, pool, fixed, variables, bound, lower):
    bound -= sum(fixed.get(x, False) for x in variables)
    free = [x for x in variables if x not in fixed]
    if (lower and bound > len(free)) or (not lower and bound < 0):
        cnf.append([])
    elif (lower and bound > 0) or (not lower and bound < len(free)):
        bounded(cnf, pool, free, bound, lower)


def encode(n, groups, maps):
    cnf, pool = CNF(), IDPool()
    edges = list(combinations(range(n), 2))
    variables = {edge: pool.id(edge) for edge in edges}

    def edge(i, j):
        return variables[min(i, j), max(i, j)]

    types = {}
    swaps = {}
    vertex = 1
    for color, (size, marked) in enumerate(groups):
        for pos in range(size):
            kind = (color, pos < marked)
            types[vertex] = kind
            swaps.setdefault(kind, []).append(vertex)
            vertex += 1

    fixed = {}
    if groups:
        for i, j in edges:
            if i == 0:
                fixed[edge(i, j)] = types[j][1]
            elif types[i][0] == types[j][0]:
                fixed[edge(i, j)] = False
        for x, value in fixed.items():
            cnf.append([x if value else -x])

    enforce_count(cnf, pool, fixed, list(variables.values()), 28, False)
    if groups:
        minimum_degree = sum(marked for _, marked in groups)
        for i in range(n):
            neighbors = [edge(i, j) for j in range(n) if i != j]
            enforce_count(cnf, pool, fixed, neighbors, minimum_degree, True)

    for four in combinations(range(n), 4):
        clique = [edge(i, j) for i, j in combinations(four, 2)]
        if all(fixed.get(x) is not False for x in clique):
            cnf.append([-x for x in clique if x not in fixed])

    # A lexicographically maximum upper-triangle word dominates its image
    # under each transposition of otherwise interchangeable vertices.
    for vertices in (swaps.values() if groups else [list(range(n))]):
        for i, j in combinations(vertices, 2):
            equal_prefix = []
            for k in range(n):
                if k in (i, j):
                    continue
                x, y = edge(i, k), edge(j, k)
                if x in fixed and y in fixed:
                    assert fixed[x] == fixed[y]
                    continue
                cnf.append(equal_prefix + [x, -y])
                following = pool.id()
                cnf.append(equal_prefix + [x, y, following])
                cnf.append(equal_prefix + [-x, -y, following])
                equal_prefix = [-following]

    for f in maps:
        if len(f) != n or set(f) - set('0123'):
            raise ValueError('invalid finite vertex-colouring map')
        cnf.append([x for (i, j), x in variables.items()
                    if f[i] == f[j] and fixed.get(x) is not False])
    return cnf


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--case', dest='name')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    with gzip.open(base / 'critical-lower-maps.json.gz', 'rt') as f:
        maps = json.load(f)
    manifest = json.loads((base / 'critical-lower-sat.json').read_text())
    cases = list(shapes())
    names = {name for name, _, _ in cases}
    if names != set(maps) or names != set(manifest['cases']):
        raise ValueError('the masks do not cover all 52 cases')
    if args.name and args.name not in names:
        parser.error('unknown case')
    args.output.mkdir(parents=True, exist_ok=True)
    checked = 0
    for name, n, groups in cases:
        if args.name and args.name != name:
            continue
        path = args.output / f'{name}.cnf'
        encode(n, groups, maps[name]).to_file(str(path))
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != manifest['cases'][name]['cnf_sha256']:
            raise ValueError(f'CNF digest mismatch for {name}')
        checked += 1
    print(f'Rebuilt and matched {checked} CNF input(s).')


if __name__ == '__main__':
    main()
