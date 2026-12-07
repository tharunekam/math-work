"""Rebuild all twelve slot graphs and verify a direct D2 separator reduction.

Run in the same directory as the registered slot graph and forced-cycle certificates.
All graph coordinates here are zero-based. Arithmetic uses only integers.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations
import json
from math import comb
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bits(indices):
    return sum(1 << i for i in indices)


def triangle_free(rows):
    return all(not (rows[i] & rows[j]) for i, row in enumerate(rows) for j in members(row))


def marked_isomorphic(source, target):
    """Send the root and its four ordered neighbours first; then match the rest."""
    def fingerprint(rows):
        return sorted(tuple(sorted((row & other).bit_count() for other in rows))
                      for row in rows)
    if fingerprint(source) != fingerprint(target):
        return False
    neighbours = list(members(source[0]))
    source_rest = sorted(set(range(12)) - {0, *neighbours})
    for root, row in enumerate(target):
        target_rest = set(range(12)) - {root, *members(row)}
        for images in permutations(members(row)):
            choices = {}
            for i in source_rest:
                choices[i] = {j for j in target_rest if all(
                    ((source[i] >> v) ^ (target[j] >> w)) & 1 == 0
                    for v, w in zip(neighbours, images))}
            if any(not c for c in choices.values()):
                continue
            def extend(options):
                if not options:
                    return True
                i = min(options, key=lambda v: len(options[v]))
                for j in options[i]:
                    nxt = {v: {w for w in cs if j != w and
                               ((source[i] >> v) ^ (target[j] >> w)) & 1 == 0}
                           for v, cs in options.items() if v != i}
                    if all(nxt.values()) and extend(nxt):
                        return True
                return False
            if extend(choices):
                return True
    return False


def rooted_census(registered):
    pairs = list(combinations(range(7), 2))
    lookup = {pair: i for i, pair in enumerate(pairs)}
    relabel = [tuple(1 << lookup[tuple(sorted((p[i], p[j])))] for i, j in pairs)
               for p in permutations(range(7))]
    seen = set()
    representatives = 0
    found = Counter()
    # The prescribed open neighbourhood of root 0 is an independent four-set.
    # Its twelve outgoing incidences leave exactly eight of the 24 edges on B.
    for edges in combinations(range(21), 8):
        code = bits(edges)
        if code in seen:
            continue
        B = [0] * 7
        for e in edges:
            i, j = pairs[e]
            B[i] |= 1 << j
            B[j] |= 1 << i
        if max(map(int.bit_count, B)) > 4 or not triangle_free(B):
            continue
        representatives += 1
        seen.update(sum(p[e] for e in edges) for p in relabel)
        triples = [bits(c) for c in combinations(range(7), 3)
                   if all(not (B[i] >> j & 1) for i, j in combinations(c, 2))]
        need = [4 - r.bit_count() for r in B]
        def fill(start, needed, rows):
            if len(rows) == 4:
                assert not any(needed)
                graph = [30, *(1 | (r << 5) for r in rows)]
                graph.extend((B[v] << 5) | bits(i + 1 for i, r in enumerate(rows) if r >> v & 1)
                             for v in range(7))
                assert all(r.bit_count() == 4 for r in graph) and triangle_free(graph)
                idx = next((i for i, sample in enumerate(registered)
                            if marked_isomorphic(graph, sample)), None)
                assert idx is not None, graph
                found[idx] += 1
                return
            for n in range(start, len(triples)):
                r = triples[n]
                residual = [x - ((r >> v) & 1) for v, x in enumerate(needed)]
                if all(0 <= x <= 3 - len(rows) for x in residual):
                    fill(n, residual, rows + [r])
        fill(0, need, [])
    assert all(not marked_isomorphic(a, b) for a, b in combinations(registered, 2))
    assert sorted(found) == list(range(12))
    return dict(seven_vertex_eight_edge_masks=comb(21, 8),
                eligible_labeled_residual_graphs=len(seen),
                eligible_residual_isomorphism_classes=representatives,
                rooted_completions_by_registered_class=dict(sorted(found.items())))


def disjoint_graph(types):
    return [bits(j for j, v in enumerate(types) if not (v & u)) for u in types]


def obstruction(rows):
    """A neighbour may be seen at most twice, including repeated slots."""
    visited = 0
    def visit(start, once, twice, prefix):
        nonlocal visited
        visited += 1
        if len(prefix) == 6:
            return prefix
        for i in range(start, len(rows)):
            adj = rows[i]
            if not (twice & adj):
                answer = visit(i, once | adj, twice | (once & adj), prefix + [i])
                if answer is not None:
                    return answer
        return None
    answer = visit(0, 0, 0, [])
    return answer, visited


def determinant(mat):
    """Fraction-free Gaussian elimination."""
    m = [row[:] for row in mat]
    last, sign = 1, 1
    for i in range(len(m)-1):
        p = next((j for j in range(i, len(m)) if m[j][i]), None)
        if p is None:
            return 0
        if i != p:
            m[p], m[i] = m[i], m[p]
            sign *= -1
        pivot = m[i][i]
        for j in range(i + 1, len(m)):
            for k in range(i + 1, len(m)):
                q, r = divmod(pivot * m[j][k] - m[j][i] * m[i][k], last)
                assert r == 0
                m[j][k] = q
        last = pivot
    return sign * m[-1][-1]


def survivor(mask, types):
    rows = disjoint_graph(types)
    assert len(rows) == 16 and triangle_free(rows)
    assert all((rows[i] & rows[j]) or (rows[i] >> j & 1)
               for i, j in combinations(range(16), 2))
    assert len(set(rows)) == 16
    ends = [bits(S) for S in combinations(range(16), 12)
            if all((bits(S) & row).bit_count() == 4 for row in rows)]
    u, v = ends
    assert (u & v).bit_count() == 8 and (u | v) == 65535
    private = next(members(u ^ v))
    active = [i for i in range(16) if i != private]
    minor = determinant([[rows[i] >> j & 1 for j in active] for i in active])
    assert minor
    def energy(h, a, b):
        return sum(a[i] * b[j] for i in members(h) for j in members(h & rows[i]) if i < j)
    U, V = [[w >> i & 1 for i in range(16)] for w in (u, v)]
    uv = [x+y for x, y in zip(U, V)]
    h = next(h for h in range(65536)
             if (h & u).bit_count() == (h & v).bit_count() == 6
             and energy(h, U, U) == energy(h, V, V) == 2 and energy(h, uv, uv) == 9)
    return dict(optional_mask=mask, types=types, endpoint_masks=ends,
                minor_deleted_index=private, integer_principal_minor=minor,
                full_half_mask=h, endpoint_costs=[2,2], doubled_midpoint_cost=9)


def main():
    raw = (HERE / 'critical-landmark-census.json').read_bytes()
    assert sha256(raw).hexdigest() == '1fdf3dcbc93bbdc7350f0af6f9a9918f6b38c2684fa578433e2c013bad7537a6'
    catalog = json.loads(raw)['4']['classes']
    graph_classes = [g['rows'] for g in catalog]
    census = rooted_census(graph_classes)
    impossible, six_old = [], {}
    for k, rows in enumerate(graph_classes):
        independent = {bits(t) for t in combinations(range(12), 4)
                       if all(not (rows[i] >> j & 1) for i, j in combinations(t, 2))}
        while True:
            refined = {b for b in independent if all(
                any((c >> i & 1) and not (b & c) for c in independent)
                for i in range(12) if not (b >> i & 1))}
            if refined == independent:
                break
            independent = refined
        assert sorted(refined) == catalog[k]['allowed_types']
        if not set(rows) <= refined:
            impossible.append(k)
        elif k in (0, 7, 8, 9):
            w = catalog[k]['six_witness']
            assert len(w) == 6 and all(sum(b >> i & 1 for i in w) == 2 for b in refined)
            six_old[k] = w
    assert impossible == [1, 2, 3, 10, 11]
    original_forced = {}
    for k in [4, 5]:
        script = HERE / f'verify_class{k}_forced_six.py'
        r = subprocess.run([sys.executable, '-B', str(script)], capture_output=True, check=True)
        assert r.stdout == (HERE / f'class{k}-forced-six.json').read_bytes()
        original_forced[k] = dict(script_sha256=sha256(script.read_bytes()).hexdigest(),
                                  receipt_sha256=sha256(r.stdout).hexdigest())
    required = set(graph_classes[6])
    all_types = catalog[6]['allowed_types']
    assert len(required) == 12 and len(all_types) == 20
    assert triangle_free(disjoint_graph(all_types))
    extras = sorted(set(all_types) - required)
    witnesses, surviving, count = {}, [], 0
    for m in range(256):
        types = sorted(required | {extras[j] for j in members(m)})
        rows = disjoint_graph(types)
        seq, visits = obstruction(rows)
        count += visits
        if seq is None:
            surviving.append(survivor(m, types))
        else:
            assert all(sum(r >> j & 1 for j in seq) <= 2 for r in rows)
            witnesses[m] = [types[j] for j in seq]
    assert [s['optional_mask'] for s in surviving] == [85, 170]
    first, second = surviving
    perm = [3,4,2,1,0,10,11,13,12,15,14,5,7,6,8,9]
    assert sorted(perm) == list(range(16))
    T, S = first['types'], second['types']
    assert all(bool(T[i] & T[j]) == bool(S[perm[i]] & S[perm[j]])
               for i in range(16) for j in range(16))
    assert {bits(perm[i] for i in members(e)) for e in first['endpoint_masks']} == set(second['endpoint_masks'])
    print(json.dumps(dict(rooted_census=census, impossible_classes=impossible,
                          old_six_witnesses=six_old, new_six_certificates=original_forced,
                          class6_optional_types=extras, class6_nodes=count,
                          class6_six_slot_witnesses=witnesses, survivor_segments=surviving,
                          quotient_isomorphism=perm), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
