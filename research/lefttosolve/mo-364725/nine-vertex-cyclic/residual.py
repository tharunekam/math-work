#!/usr/bin/env python3
"""Complete the 149 residual C7 orbits with signed integer minors or field homology."""
import json
import random
from collections import Counter
from enumerate import (EDGES, TRIANGLES, TETRAHEDRA, TET_BOUNDARY, ORBIT_BITS, NORMALIZER,
                       bit_indices, classify)


def signed_matrix(faces, subfaces, apex):
    rows = [s for s in subfaces if apex not in s]
    pos = {s: i for i, s in enumerate(rows)}
    matrix = [[0]*len(faces) for _ in rows]
    for j, f in enumerate(faces):
        for i in range(len(f)):
            g = f[:i] + f[i+1:]
            if g in pos:
                matrix[pos[g]][j] = (-1)**i
    return matrix


def pivot_rows(rows, order, prime):
    basis = {}
    physical_rows = []
    for i in order:
        row = [x % prime for x in rows[i]]
        for j in range(len(row)):
            a = row[j]
            if not a:
                continue
            if j not in basis:
                inv = pow(a, -1, prime)
                basis[j] = [x*inv % prime for x in row]
                physical_rows.append(i)
                break
            b = basis[j]
            for k in range(j, len(row)):
                row[k] = (row[k] - a*b[k]) % prime
    return physical_rows


def determinant(matrix):
    a = [r.copy() for r in matrix]
    sign, denom = 1, 1
    for j in range(len(a)-1):
        if not a[j][j]:
            pivot = next((p for p in range(j+1, len(a)) if a[p][j]), None)
            if pivot is None:
                return 0
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        b = a[j][j]
        for i in range(j+1, len(a)):
            c = a[i][j]
            for k in range(j+1, len(a)):
                n = a[i][k]*b - c*a[j][k]
                assert n % denom == 0
                a[i][k] = n // denom
        denom = b
    return sign*a[-1][-1] if a else 1


def primes(n):
    n = abs(n)
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def solve(mask):
    forced = sum(ORBIT_BITS[i] for i in bit_indices(mask))
    ids = list(bit_indices(forced))
    tets = [TETRAHEDRA[i] for i in ids]
    tri_ids = sorted({j for i in ids for j in TET_BOUNDARY[i]})
    triangles = [TRIANGLES[i] for i in tri_ids]
    lower = signed_matrix(triangles, EDGES, 8)
    rng = random.Random(mask)
    checked_primes = set()
    charts = [signed_matrix(tets, TRIANGLES, v) for v in (8,7,0)]
    for trial in range(60):
        for apex, matrix in zip((8,7,0),charts):
            order = list(range(len(matrix)))
            if trial == 0:
                order.sort(key=lambda i: sum(x != 0 for x in matrix[i]))
            else:
                rng.shuffle(order)
            rows = pivot_rows(matrix, order, 2)
            assert len(rows) == len(tets)
            det = determinant([matrix[i] for i in rows])
            assert det % 2
            if abs(det) == 1:
                return ["unit", apex, sorted(rows)]
            for p in primes(det):
                if p in checked_primes:
                    continue
                checked_primes.add(p)
                r = len(pivot_rows(matrix, range(len(matrix)), p))
                if r < len(tets):
                    return ["top_kernel", p, r]
                q = len(pivot_rows(lower, range(len(lower)), p))
                if len(triangles)-q > len(tets):
                    return ["middle_homology", p, q]
    return ["unresolved"]


def main():
    import sys
    with open(sys.argv[1]) as f:
        masks = json.load(f)["unresolved_representatives"]
    certificates = {}
    totals = Counter()
    for mask in masks:
        assert classify(mask)[0] == "unresolved"
        result = solve(mask)
        members = tuple(bit_indices(mask))
        orbit_size = len({sum(1 << g[i] for i in members) for g in NORMALIZER})
        totals[result[0]] += orbit_size
        certificates[str(mask)] = result
    print(json.dumps({"families":dict(sorted(totals.items())), "certificates":certificates},
                     sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
