"""Build actual MO-364725 inputs and their integral completions.

Usage: python3 onepoint_originals.py /path/to/cores23.jsonl
The file onepoint_replay.py must be alongside this script.
"""
import itertools
import json
from pathlib import Path
import sys

from onepoint_replay import determinant, incidences, wedge


def subsets(full):
    mask = full
    while True:
        yield mask
        if not mask:
            break
        mask = (mask-1) & full


def closure(facets):
    return {s for f in facets for s in subsets(f)}


def cone(vertex, complex_):
    return complex_ | {s | (1 << vertex) for s in complex_}


def graph_tree(complex_):
    parts = [{i} for i in range(8)]
    edges = []
    for s in sorted(complex_):
        if s.bit_count() != 2:
            continue
        endpoints = [i for i in range(8) if s & (1 << i)]
        left, right = [next(c for c in parts if i in c) for i in endpoints]
        if left is right:
            continue
        parts.remove(right)
        left.update(right)
        edges.append(s)
    assert len(parts) == 1
    return closure(edges)


def build(record, copies):
    k, m = copies+3, copies+8
    d = k-2
    all_vertices = (1 << m)-1
    base_facets = record["top_simplices"]
    old = closure(base_facets)
    lower_tree = graph_tree(old)
    for t in range(2, copies+1):
        # Split vertex 0 into new a=0 and b=1. All older labels shift one place.
        old_tree_dim = t-1
        inside = cone(0, {s << 1 for s in lower_tree})
        deletion = {s << 1 for s in old if not s & 1 and s.bit_count() <= old_tree_dim+1}
        outside = cone(1, deletion)
        assert inside & outside == {s << 1 for s in lower_tree}
        lower_tree = inside | outside
        old = closure(wedge(base_facets, [], t)[0])
        assert lower_tree <= old
        assert {s for s in old if s.bit_count() <= old_tree_dim+1} <= lower_tree
        assert max(map(int.bit_count, lower_tree)) == old_tree_dim+2
    apex = m-1
    assert {s for s in old if s.bit_count() < d} <= lower_tree
    assert old & cone(apex, lower_tree) == lower_tree
    lifted = old | cone(apex, lower_tree)
    expansions = 0
    for size in range(1, d+1):
        for vertices in itertools.combinations(range(m-1), size):
            s = sum(1 << v for v in vertices)
            if s in lifted:
                continue
            coface = s | (1 << apex)
            assert coface not in lifted
            assert all((coface ^ (1 << v)) in lifted for v in vertices)
            lifted.update([s, coface])
            expansions += 1
    assert all(s in lifted for s in range(all_vertices+1) if s.bit_count() <= d)
    top, rows = wedge(base_facets, record["selected_ridges"], copies)
    assert set(top) == {s for s in lifted if s.bit_count() == k}
    table = incidences(top)
    assert min(map(len, table.values())) >= 2
    det = determinant([[table[r].get(j, 0) for j in range(len(top))] for r in rows])
    assert abs(det) == 1
    tree = {s for s in lifted if s.bit_count() <= d+1} - set(rows)
    def dual(K):
        return {s for s in range(all_vertices+1) if (all_vertices ^ s) not in K}
    X, Y = dual(lifted), dual(tree)
    assert X <= Y and all(1 << v in X for v in range(m))
    assert max(map(int.bit_count, X)) == max(map(int.bit_count, Y)) == 6
    assert all(s in X for s in range(all_vertices+1) if s.bit_count() <= 4)
    assert all(s in Y for s in range(all_vertices+1) if s.bit_count() <= 5)
    missing = {s for s in range(all_vertices+1) if s.bit_count() == 5 and s not in X}
    assert len(missing) == len(top) == 9*k-13
    top_added = [s for s in Y-X if s.bit_count() == 6]
    assert len(top_added) == len(missing)
    spectrum = {}
    for s in range(all_vertices+1):
        if s.bit_count() == 6:
            count = sum((s ^ (1 << v)) in missing for v in range(m) if s & (1 << v))
            spectrum[count] = spectrum.get(count, 0)+1
    assert 1 not in spectrum
    return dict(k=k, n=5, m=m, old_top_faces=sum(s.bit_count()==6 for s in X),
                missing_ridges=len(missing), added_top_faces=len(top_added),
                expansion_pairs=expansions, physical_determinant=det,
                candidate_top_faces_by_missing_ridges=spectrum)


if __name__ == "__main__":
    rows = [json.loads(s) for s in Path(sys.argv[1]).read_text().splitlines() if s.strip()]
    for copies in (1, 2, 3, 5):
        print(json.dumps(build(rows[2], copies), sort_keys=True))
