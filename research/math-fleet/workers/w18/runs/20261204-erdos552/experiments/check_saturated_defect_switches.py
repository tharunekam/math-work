"""Exact checks of saturated defect models. Reuses the frozen base field code."""

import hashlib
import json
from pathlib import Path
from check_defect_structure import Field, delete, defect, members, symplectic


def audit_saturation(A):
    N = len(A)
    universe = (1 << N) - 1
    nonedges = 0
    for i in range(N):
        two = 0
        for j in members(A[i]):
            two |= A[j]
        three = 0
        for j in members(two):
            three |= A[j]
        missing = universe & ~((1 << i) | A[i])
        assert missing & ~three == 0
        nonedges += missing.bit_count()
    return nonedges // 2


def add_edges(A, edges):
    result = A.copy()
    for u, v in edges:
        assert u != v and not ((result[u] >> v) & 1)
        result[u] |= 1 << v
        result[v] |= 1 << u
    return result


def single(F, points, G):
    index = {p: i for i, p in enumerate(points)}
    q = F.q
    c = next(c for c in range(2, q) if F.mul(c, c) ^ c ^ 1)
    inv = F.inv(c)
    v, w, a = [index[p] for p in [(1, 0), (0, c), (0, 1)]]
    removed = [(v, a)]
    Z = []
    for t in range(1, q):
        z, b = index[(1, t)], index[(inv, 1 ^ F.mul(t, inv))]
        removed.append((z, b))
        Z.append(z)
    H, losses = delete(G, removed)
    assert max(losses) == 1
    A = add_edges(H, [(a, w)])
    E = defect(A)
    n = audit_saturation(A)
    zm = sum(1 << z for z in Z)
    assert zm & ~E[v] == 0 and all(E[z] & zm == 0 for z in Z)
    z_c = index[(1, c)]
    assert (E[v] >> z_c) & 1
    assert E[v] & E[z_c] == 0
    assert E[v].bit_count() == E[z_c].bit_count() == 2 * q - 2
    assert E[v] & E[w] == 0
    assert min(r.bit_count() for r in E) == q - 2
    return {"q": q, "N": len(points), "deleted_matching_size": q,
            "new_edges": 1, "all_nonedges_tested_for_saturation": n,
            "min_graph_degree": min(r.bit_count() for r in A),
            "min_defect_degree": q-2, "independent_star_leaves": len(Z),
            "triangle_free_defect_edge_endpoint_degrees": [2*q-2, 2*q-2],
            "old_distinguished_nonedge_codegree_after_switch": 0}


def mobius(F, points, G):
    index = {p: i for i, p in enumerate(points)}
    q = F.q
    def T(a):
        return F.inv(a ^ 1)
    seen = set()
    pairs = []
    fixed = []
    for a in range(2, q):
        if a in seen:
            continue
        b = T(a)
        if a == b:
            fixed.append(a)
            seen.add(a)
            continue
        c = T(b)
        assert T(c) == a and len({a,b,c}) == 3
        seen |= {a,b,c}
        pairs.append((a,b))
    assert len(seen) == q-2 and len(fixed) <= 2
    assert 3*len(pairs) >= q-4 and 2*len(pairs) <= q-4
    removed = []
    added = []
    witnesses = []
    for a,b in pairs:
        ia, ib = F.inv(a), F.inv(b)
        added.append((index[(0,ia)], index[(0,ib)]))
        for t in range(q):
            removed.append((index[(a,t)], index[(b,F.mul(1 ^ F.mul(b,t),ia))]))
        witnesses.extend([index[(b,0)], index[(b,b)]])
    H, losses = delete(G, removed)
    assert max(losses) == 1
    A = add_edges(H, added)
    E = defect(A)
    nonedges = audit_saturation(A)
    v, w, h = [index[p] for p in [(1,0),(1,1),(0,1)]]
    assert A[v] & A[w] == 1 << h
    assert not ((E[v] >> w) & 1)
    actual = E[v] & E[w]
    assert all((actual >> z) & 1 for z in witnesses)
    for u,p in removed:
        for center,partner in [(u,p),(p,u)]:
            leaves = [z for z in members(G[partner]) if z != center and points[z][0] != 0]
            mask = sum(1 << z for z in leaves)
            assert len(leaves) == q-2 and mask & ~E[center] == 0
            assert all(E[z] & mask == 0 for z in leaves)
    return {"q": q, "N": len(points), "mobius_fixed_points": fixed,
            "chosen_column_pairs": pairs, "deleted_matching_size": len(removed),
            "new_edges": len(added), "all_nonedges_tested_for_saturation": nonedges,
            "min_graph_degree": min(r.bit_count() for r in A),
            "distinguished_defect_nonedge": [[1,0],[1,1]],
            "proved_distinct_common_defect_neighbors": len(witnesses),
            "actual_common_defect_neighbors": actual.bit_count(),
            "large_induced_star_centers": 2*len(removed),
            "independent_leaves_per_center": q-2}


if __name__ == '__main__':
    results = {"same_matching_one_edge_alternate_extension": [],
               "mobius_three_cycle_pairing": []}
    for q in [8,16,32]:
        F = Field(q)
        points, G = symplectic(F)
        results['same_matching_one_edge_alternate_extension'].append(single(F,points,G))
        results['mobius_three_cycle_pairing'].append(mobius(F,points,G))
    here = Path(__file__).parent
    results['status'] = 'exact finite checks; infinite results paper-proved, not Lean-certified'
    results['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    results['base_source_sha256'] = hashlib.sha256((here/'check_defect_structure.py').read_bytes()).hexdigest()
    (here/'saturated-defect-switch-checks.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps({'all_assertions_passed':True, 'single_switch_cases':3, 'mobius_cases':3}))
