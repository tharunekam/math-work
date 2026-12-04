#!/usr/bin/env python3
"""Independent finite enumeration of visible plane-complement supports.

Uses row reduction instead of cofactor enumeration and binomial-series jets
instead of the author's cubic-recursion jets. No author code is imported.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
import numpy as np
from cubic_fiber_audit import old_roots, symbolic_labels
from cubic_contact_audit import binomial_series, rref, nullvector

HERE = Path(__file__).resolve().parent
P = 103

def conjugate(label):
    seed, code = divmod(label, 27)
    return seed*27 + 9*(-(code//9) % 3) + 3*(-(code//3 % 3) % 3) + (-(code % 3) % 3)

def jets(point, gaps):
    h, j, k, w = point
    if w:
        delta = [0, 3*h*h % P, 3*h % P, 1]+[0]*6
        jj = [j*x % P for x in binomial_series([x*pow(j, -3, P) % P for x in delta], Fraction(1, 3), P)]
        kk = [k*x % P for x in binomial_series([x*pow(k, -3, P) % P for x in delta], Fraction(1, 3), P)]
        coordinates = [[h, 1]+[0]*8, jj, kk, [1]+[0]*9]
    else:
        jj = [j*x % P for x in binomial_series([0, 0, 0, gaps[0]]+[0]*6, Fraction(1, 3), P)]
        kk = [k*x % P for x in binomial_series([0, 0, 0, gaps[1]]+[0]*6, Fraction(1, 3), P)]
        coordinates = [[1]+[0]*9, jj, kk, [0, 1]+[0]*8]
    return list(map(list, zip(*coordinates)))

def projected_support(support, omit):
    multiplicities = {}
    for label, multiplicity in support:
        seed, code = divmod(label, 27)
        phases = (code//9, code//3 % 3, code % 3)
        if omit == 3:
            key = (seed, (phases[1]-phases[0]) % 3, (phases[2]-phases[0]) % 3)
            ramification = 3 if seed == 2 else 1
        elif seed == 2:
            kept = [phases[i] for i in range(3) if i != omit]
            key, ramification = (seed, (kept[1]-kept[0]) % 3), 1
        else:
            key, ramification = (seed, *(phases[i] for i in range(3) if i != omit)), 1
        multiplicities[key] = max(multiplicities.get(key, 0), (multiplicity+ramification-1)//ramification)
    return sum(multiplicities.values())

def eadd(a, b):
    return a[0]+b[0], a[1]+b[1]

def emul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]-a[1]*b[1]

def eneg(a):
    return -a[0], -a[1]

def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    value = (0, 0)
    for i, x in enumerate(matrix[0]):
        minor = [[v for j, v in enumerate(row) if j != i] for row in matrix[1:]]
        term = emul(x, determinant(minor))
        value = eadd(value, eneg(term) if i % 2 else term)
    return value

def classify(support):
    if any(projected_support(support, omitted) <= 2 for omitted in range(4)):
        return 'projected length at most two'
    seeds = {label//27 for label, _ in support}
    assert len(seeds) == 1
    if seeds == {2}:
        return 'boundary tangent' if any(n > 1 for _, n in support) else 'infinity plane'
    assert len(support) == 5 and all(n == 1 for _, n in support)
    omega = ((1, 0), (0, 1), (-1, -1))
    points = [[omega[label//9 % 3], omega[label//3 % 3], omega[label % 3], (1, 0)] for label, _ in support]
    for triple in combinations(points, 3):
        normal = []
        for i in range(4):
            minor = [[v for j, v in enumerate(row) if j != i] for row in triple]
            n = determinant(minor)
            normal.append(eneg(n) if i % 2 else n)
        if any(n != (0, 0) for n in normal):
            break
    else:
        raise AssertionError('no unique plane')
    for point in points:
        total = (0, 0)
        for a, b in zip(normal, point):
            total = eadd(total, emul(a, b))
        assert total == (0, 0)
    if (0, 0) in normal:
        return 'one seed, omitted coordinate'
    signs = [1 if n == eneg(normal[3]) else -1 if n == normal[3] else 0 for n in normal[:3]]
    assert sorted(signs) == [-1, 1, 1]
    return f'quartic plane seed {next(iter(seeds))} negative axis {signs.index(-1)+1}'

def main():
    roots = old_roots(7, P)
    labels = symbolic_labels(roots, P)
    points = {data[0]: point for point, data in labels.items()}
    gaps = [(roots[i][0]**3-roots[0][0]**3) % P for i in (1, 2)]
    J = np.array([jets(points[i], gaps) for i in range(63)], dtype=np.int64)
    normals = set()
    for ids in combinations_with_replacement(range(63), 3):
        rows = [J[label, ids[:i].count(label)].tolist() for i, label in enumerate(ids)]
        _, pivot = rref(rows, P)
        if len(pivot) != 3:
            continue
        vector = nullvector(rows, P)
        factor = pow(next(x for x in vector if x), -1, P)
        normals.add(tuple(x*factor % P for x in vector))
    candidates = set()
    vectors = np.array(sorted(normals), dtype=np.int64)
    cc = [conjugate(i) for i in range(63)]
    for start in range(0, len(vectors), 100):
        values = (vectors[start:start+100] @ J.reshape(-1, 4).T % P).reshape(-1, 63, 10)
        assert np.all(np.any(values != 0, axis=2))
        orders = np.argmax(values != 0, axis=2)
        orders = np.minimum(orders, orders[:, cc])
        for row in orders:
            if sum(row) < 5:
                continue
            orbits = []
            for label in range(63):
                if row[label] and label <= cc[label]:
                    orbit = [label] if label == cc[label] else [label, cc[label]]
                    orbits.append((orbit, int(row[label])))
            for amounts in product(*(range(n+1) for _, n in orbits)):
                if sum(len(orbit)*n for (orbit, _), n in zip(orbits, amounts)) != 5:
                    continue
                candidates.add(tuple(sorted((label, n) for (orbit, _), n in zip(orbits, amounts) for label in orbit if n)))
    assert len(candidates) == 122
    counts = Counter(classify(support) for support in candidates)
    assert counts['projected length at most two'] == 35
    assert counts['boundary tangent'] == 3 and counts['infinity plane'] == 6
    assert counts['one seed, omitted coordinate'] == 72
    assert sum(n for key, n in counts.items() if key.startswith('quartic plane')) == 6
    receipt = {'p': P, 'u': 7, 'jet_determined_planes': len(normals),
               'stable_degree_five_supports': len(candidates), 'classification': dict(sorted(counts.items())),
               'all_supports': [list(support) for support in sorted(candidates)],
               'independent_row_reduction_and_binomial_jets': True,
               'root_solved': False, 'lean_checker_pass': False}
    (HERE/'quartic_plane_audit.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({k: v for k, v in receipt.items() if k != 'all_supports'}, indent=2))

if __name__ == '__main__':
    main()
