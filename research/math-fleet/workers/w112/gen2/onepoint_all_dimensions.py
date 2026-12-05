"""Reconstruct the closed examples on m=n+k vertices for arbitrary n>=4, k>=4."""
import itertools
import json
from pathlib import Path
import sys

from onepoint_originals import closure, cone
from onepoint_replay import determinant, incidences, wedge


def masks(vertices, size):
    for items in itertools.combinations(vertices, size):
        yield sum(1 << i for i in items)


def complete_graph(K, vertices):
    added = 0
    while True:
        missing = [e for e in masks(vertices, 2) if e not in K]
        if not missing:
            return added
        for edge in missing:
            pair = [v for v in vertices if edge & (1 << v)]
            via = next((v for v in vertices if v not in pair and
                        all((1 << v) | (1 << w) in K for w in pair)), None)
            if via is not None:
                coface = edge | (1 << via)
                assert coface not in K
                K.update([edge, coface])
                added += 1
                break
        else:
            raise ValueError("graph is disconnected")


def build(record, n, k):
    assert n >= 4 and k >= 4
    m = n+4
    K = closure(record["top_simplices"])
    for v in range(8, m):
        K.update(closure([(1 << (v-1)) | (1 << v)]))
    expansion_counts = [complete_graph(K, range(m))]
    for size in range(3, k-1):
        # The old full skeleton ends at size-1. The two copies have labels 0,1.
        deletion = {s << 1 for s in K if not s & 1}
        K = cone(0, {s << 1 for s in K}) | cone(1, deletion)
        m += 1
        missing = [s for s in masks(range(m), size) if s not in K]
        for s in missing:
            assert not s & 3
            coface = s | 1
            assert coface not in K
            assert all((coface ^ (1 << v)) in K for v in range(m) if s & (1 << v))
            K.update([s, coface])
        expansion_counts.append(len(missing))
    assert m == n+k
    assert all(f in K for f in masks(range(m), k-2))
    top, rows = wedge(record["top_simplices"], record["selected_ridges"], k-3)
    assert set(top) == {s for s in K if s.bit_count() == k}
    assert max(map(int.bit_count, K)) == k
    table = incidences(top)
    det = determinant([[table[r].get(j, 0) for j in range(len(top))] for r in rows])
    assert abs(det) == 1
    universe = (1 << m)-1
    tree = {s for s in K if s.bit_count() < k} - set(rows)
    def dual(F):
        return {s for s in range(universe+1) if (universe ^ s) not in F}
    X, Y = dual(K), dual(tree)
    assert X <= Y and all(1 << v in X for v in range(m))
    assert max(map(int.bit_count, X)) == max(map(int.bit_count, Y)) == n+1
    assert all(s in X for s in masks(range(m), n-1))
    missing = {s for s in masks(range(m), n) if s not in X}
    assert all(s in Y for s in missing)
    assert len(missing) == len(top) == 9*k-13
    histogram = {}
    for s in masks(range(m), n+1):
        count = sum((s ^ (1 << v)) in missing for v in range(m) if s & (1 << v))
        histogram[count] = histogram.get(count, 0)+1
    assert set(histogram) == {0, 2, 3} and histogram[3] == 2*k-2
    added = sum(s.bit_count() == n+1 for s in Y-X)
    assert added == len(missing)
    return dict(n=n, k=k, m=m, missing_ridges=len(missing), new_top_faces=added,
                old_top_faces=sum(s.bit_count()==n+1 for s in X), physical_unit=det,
                bad_cofaces=histogram[3], single_missing_ridge_cofaces=0,
                elementary_expansions=expansion_counts)


if __name__ == "__main__":
    data = [json.loads(s) for s in Path(sys.argv[1]).read_text().splitlines() if s.strip()]
    for dim, codim in [(4,4), (4,5), (4,6), (4,8), (5,5), (7,6)]:
        print(json.dumps(build(data[2], dim, codim), sort_keys=True))
