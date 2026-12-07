"""Exact component, integral-anchor and modular checks for short-defect graphs."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json

from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form


def make_graph(row, span, step, variant):
    n = len(row)
    vertices = list(combinations(range(n), 3))
    sums = [sum(row[i] for i in triple) for triple in vertices]
    all_triples = list(combinations_with_replacement(row, 3))
    assert len(set(map(sum, all_triples))) == len(all_triples)
    groups = defaultdict(list)
    for v, physical in enumerate(sums):
        groups[physical % step, physical // (step * span)].append(v)
    edges, deleted = [], 0
    for group in groups.values():
        for i, j in combinations(sorted(group, key=sums.__getitem__), 2):
            record = vertices[j] + vertices[i]
            assert sums[j] > sums[i] and (sums[j] - sums[i]) % step == 0
            k = (sums[j] - sums[i]) // step
            assert 0 < k < span
            if len(set(record)) < 6:
                deleted += 1
                continue
            # The stronger deletion deliberately depends on the particular edge and on one projection.
            if variant and (k % 11 == 0 or (record[0]+2*record[3]+record[5]) % 7 == 0
                            or (13*i+7*j+k) % 19 == 0):
                deleted += 1
                continue
            edges.append((i, j, k))
    parent = list(range(len(vertices)))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    columns = []
    for i, j, k in edges:
        parent[find(i)] = find(j)
        v = [int(t in vertices[j])-int(t in vertices[i]) for t in range(n)]
        assert sum(x*x for x in v) == 6 and sum(x*y for x,y in zip(row,v)) == k*step
        columns.append(v)
    components = len({find(i) for i in range(len(vertices))})
    bins = len(groups)
    assert components >= bins and (components-bins)**2 <= 2*bins*deleted
    return vertices, columns, components, bins, deleted


def rank_mod(rows, prime, n):
    pivots = {}
    for row in rows:
        v = [x % prime for x in row]
        for j in range(n):
            if not v[j]:
                continue
            if j not in pivots:
                inv = pow(v[j], -1, prime)
                pivots[j] = [(inv*x) % prime for x in v]
                break
            factor = v[j]
            v = [(x-factor*y) % prime for x,y in zip(v,pivots[j])]
    return len(pivots)


def audit(row, span, step, variant, composites):
    vertices, rows, components, bins, deleted = make_graph(row, span, step, variant)
    n = len(row)
    rel = Matrix(rows).T if rows else zeros(n,0)
    basis = hermite_normal_form(rel)
    anchors = []
    coordinates = eye(n)
    for i in range(n):
        expanded = hermite_normal_form(basis.row_join(coordinates[:,i]))
        if expanded != basis:
            anchors.append(i)
            basis = expanded
    assert basis == coordinates and comb(len(anchors), 3) <= components
    for prime in (2,3,5,7):
        assert rank_mod(rows, prime, n) >= n-len(anchors)
    composite_count = 0
    if composites:
        modulus = 4
        seen = set()
        for labels in product(range(modulus), repeat=n):
            if any(sum(a*b for a,b in zip(labels,r)) % modulus for r in rows):
                continue
            anchor_values = tuple(labels[i] for i in anchors)
            assert anchor_values not in seen
            seen.add(anchor_values)
        composite_count = len(seen)
    return len(rows), components, len(anchors), deleted, composite_count


def main():
    base = (0,1,4,26,38,83,126,300)
    subrows = [base[:6], base[:7], base, tuple(base[i] for i in (0,1,3,4,5,6,7))]
    stats = Counter()
    observed = set()
    for index,row in enumerate(subrows):
        for span,step,variant in product((4,13,43,97),(1,2,5,11),(0,1)):
            full = index == 0 and (span,step) in ((13,1),(97,2))
            edges,comps,anchors,deleted,mod4 = audit(row,span,step,variant,full)
            stats.update(graphs=1, keptEdges=edges, deletedEdges=deleted, primeRankChecks=4,
                         compositeAssignmentsChecked=(4**len(row) if full else 0),
                         compositeKernelSolutions=mod4)
            observed.add((len(row),anchors,comps))
    print(json.dumps(dict(sorted(stats.items())) | {'distinctSiteAnchorComponentProfiles':len(observed)}, indent=2))


if __name__ == '__main__':
    main()
