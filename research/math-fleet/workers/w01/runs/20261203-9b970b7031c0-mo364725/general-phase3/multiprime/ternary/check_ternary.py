"""Two exact simplicial certificates. Requires Python and SymPy.

First exhaust all rational two-trees of the full simplex on six vertices.
Then find an actual U(2,5) minor in the two-boundaries on thirteen vertices
by contracting 64 independent triangles to a rank-two quotient.
"""
from collections import Counter
from itertools import combinations
from math import comb
import json
from sympy import Matrix, zeros


def chart(m):
    rows = {s: k for k, s in enumerate(combinations(range(1, m), 2))}
    triangles = list(combinations(range(m), 3))
    columns = []
    for tri in triangles:
        col = []
        for i in range(3):
            edge = tri[:i] + tri[i+1:]
            if edge in rows:
                col.append((rows[edge], (-1) ** i))
        columns.append(col)
    return rows, triangles, columns


def six_census():
    rows, triangles, columns = chart(6)
    rank = len(rows)
    counts = Counter()
    witness = {}

    # Each state is the wedge product of the selected columns, indexed by
    # a row subset. Append one more column using signed exterior products.
    def visit(start, selected, coeff):
        left = rank - len(selected)
        if not coeff:
            counts[0] += comb(len(columns) - start, left)
            return
        if not left:
            value = abs(coeff[(1 << rank) - 1])
            counts[value] += 1
            witness.setdefault(value, [triangles[i] for i in selected])
            return
        for j in range(start, len(columns) - left + 1):
            new = Counter()
            for mask, c in coeff.items():
                for row, entry in columns[j]:
                    if not mask >> row & 1:
                        sign = -1 if (mask >> (row+1)).bit_count() % 2 else 1
                        new[mask | (1 << row)] += c * entry * sign
            visit(j+1, selected + [j], {m: v for m, v in new.items() if v})

    visit(0, [], {0: 1})
    assert sum(counts.values()) == comb(20, 10)
    assert set(counts) == {0, 1, 2}
    return dict(triangles=len(columns), chart_rank=rank,
                absolute_determinant_histogram=dict(sorted(counts.items())),
                nonbinary_witness=witness[2])


def thirteen_minor():
    m = 13
    rows, triangles, columns = chart(m)
    mat = zeros(len(rows), len(columns))
    for j, col in enumerate(columns):
        for i, x in col:
            mat[i, j] = x
    # Degree-three simplicial Moore disk, then edge/triangle expansions to
    # a complete graph. These are only a deterministic source of a chart.
    kept = []
    for i in range(9):
        nxt = (i+1) % 9
        kept.extend(tuple(sorted(t)) for t in
                    [(3+i, 3+nxt, nxt % 3), (3+i, i % 3, nxt % 3),
                     (12, 3+i, 3+nxt)])
    edges = {e for t in kept for e in combinations(t, 2)}
    for _ in range(comb(m, 2) - len(edges)):
        for t in triangles:
            missing = [e for e in combinations(t, 2) if e not in edges]
            if len(missing) == 1:
                kept.append(t)
                edges.add(missing[0])
                break
        else:
            raise AssertionError("graph did not complete")
    assert len(kept) == len(set(kept)) == len(rows)
    basis = mat[:, [triangles.index(t) for t in kept]]
    determinant = int(basis.det(method="domain-ge"))
    assert abs(determinant) == 3
    conversion = basis.inv(method="DM") * mat
    for a, b in combinations(range(len(rows)), 2):
        representatives = {}
        for j, t in enumerate(triangles):
            x, y = conversion[a, j], conversion[b, j]
            if not (x or y):
                continue
            key = ("inf" if not y else str(x / y))
            representatives.setdefault(key, (t, [str(x), str(y)]))
            if len(representatives) == 5:
                chosen = list(representatives.values())
                # Verify the U(2,5) minor without using the pivot program's
                # proportionality comparison. Every pair completes the
                # same 64 contracted columns to a full-rank basis.
                contracted = [s for i, s in enumerate(kept) if i not in (a, b)]
                ids = [triangles.index(t) for t in contracted]
                pair_dets = []
                for (t, _), (u, _) in combinations(chosen, 2):
                    det = int(mat[:, ids + [triangles.index(t), triangles.index(u)]]
                              .det(method="domain-ge"))
                    assert det
                    pair_dets.append(det)
                return dict(vertices=m, chart_rank=len(rows), initial_basis_det=determinant,
                            contracted=contracted, five_triangles=[t for t, _ in chosen],
                            quotient_coordinates=[v for _, v in chosen],
                            determinants_after_adding_each_pair=pair_dets)
    raise AssertionError("no uniform minor found")


if __name__ == "__main__":
    print(json.dumps(dict(six=six_census(), thirteen=thirteen_minor()), indent=2))
