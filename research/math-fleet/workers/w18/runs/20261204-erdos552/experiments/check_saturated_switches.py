"""Direct checks of maximality and defect stars for the parallel-column switches."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from check_defect_structure import Field, symplectic, members


def run(q):
    field = Field(q)
    points, original = symplectic(field)
    index = {p: i for i, p in enumerate(points)}
    graph = original.copy()
    axis = sum(1 << i for i, (x, _) in enumerate(points) if x == 0)
    k = (q - 4) // 2
    matched = {}
    for j in range(k):
        A, B = 2*j+1, 2*j+2
        a, w = index[0, field.inv(A)], index[0, field.inv(B)]
        assert not graph[a] & (1 << w)
        graph[a] |= 1 << w
        graph[w] |= 1 << a
        for t in range(q):
            u = index[A, t]
            p = index[B, field.mul(field.inv(A), 1 ^ field.mul(B,t))]
            assert u not in matched and p not in matched
            assert graph[u] & (1 << p)
            matched[u], matched[p] = p, u
            graph[u] ^= 1 << p
            graph[p] ^= 1 << u
    N = len(points)
    all_points = (1 << N)-1
    degs = Counter(mask.bit_count() for mask in graph)
    assert min(degs) == q-1
    assert len(matched) == 2*k*q
    defect = [0]*N
    ordered_nonedges = 0
    for i, ns in enumerate(graph):
        missing = all_points & ~((1 << i) | ns)
        two = 0
        for j in members(ns):
            nxt = graph[j] & ~(1 << i)
            assert not (two & nxt), "two distinct common neighbors"
            two |= nxt
        defect[i] = all_points & ~((1 << i) | two)
        three = 0
        for j in members(two):
            three |= graph[j]
        # On a nonedge, a three-step walk cannot repeat a vertex.
        assert not (missing & ~three), "unsaturated missing edge"
        ordered_nonedges += missing.bit_count()
    for u, p in matched.items():
        leaves = original[p] & ~(axis | (1 << u))
        assert leaves.bit_count() == q-2
        assert not (leaves & ~defect[u])
        assert all(not (defect[z] & leaves) for z in members(leaves))
    return {"q":q,"order":N,"k":k,"deleted_edges":k*q,"added_edges":k,
            "graph_degree_counts": dict(sorted(degs.items())),
            "checked_unordered_nonedges":ordered_nonedges//2,
            "four_cycle_free":True,"edge_maximal_four_cycle_free":True,
            "verified_distinct_star_centers":len(matched),
            "independent_leaves_per_center":q-2}


if __name__ == "__main__":
    here = Path(__file__).parent
    result = {"status":"finite graph enumeration, not Lean verification",
              "sources":{name:sha256((here/name).read_bytes()).hexdigest()
                  for name in ["check_saturated_switches.py","check_defect_structure.py"]},
              "cases":[run(q) for q in [8,16,32]]}
    (here/"saturated-switch-checks.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
