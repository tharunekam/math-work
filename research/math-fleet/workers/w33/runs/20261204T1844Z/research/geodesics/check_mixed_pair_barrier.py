#!/usr/bin/env python3
"""Independent finite checks for the mixed-pair degree barrier."""
import hashlib
import itertools
import json
import math
from pathlib import Path


def data(a, b):
    left = tuple(range(a))
    right = tuple(range(a, a + b))
    pairs = tuple((i, z) for i in left for z in right)
    arms = tuple((1 << s, (1 << i) | (1 << z))
                 for i, z in pairs for s in (i, z))
    triples = []
    for z in right:
        for i, j in itertools.combinations(left, 2):
            u, v = (1 << i) | (1 << z), (1 << j) | (1 << z)
            triples.append(((1 << z, u), (1 << z, v),
                            (u, u | v), (v, u | v)))
    for i in left:
        for z, w in itertools.combinations(right, 2):
            u, v = (1 << i) | (1 << z), (1 << i) | (1 << w)
            triples.append(((1 << i, u), (1 << i, v),
                            (u, u | v), (v, u | v)))
    return left, right, pairs, arms, tuple(triples)


def bound(a, b, edges):
    left, right, pairs, _, _ = data(a, b)
    k = [sum((1 << i, (1 << i) | (1 << z)) in edges for z in right)
         for i in left]
    ell = [sum((1 << z, (1 << i) | (1 << z)) in edges for i in left)
           for z in right]
    exact = a * b * (a + b - 2) + sum(x - math.comb(x, 2) for x in k + ell)
    # Twice the alternative expression avoids any float arithmetic.
    stable2 = a * b * (a + b + 2)
    stable2 += 2 * sum((b - 2) * (b - x) - math.comb(b - x, 2) for x in k)
    stable2 += 2 * sum((a - 2) * (a - x) - math.comb(a - x, 2) for x in ell)
    assert stable2 == 2 * exact
    return exact


def mixed_degree_sum(a, b, edges):
    pair_vertices = {(1 << i) | (1 << z)
                     for i in range(a) for z in range(a, a + b)}
    return sum((u in pair_vertices) + (v in pair_vertices) for u, v in edges)


def check_bipartite_moment(a, b, edges):
    selected = [(i, z) for i in range(a) for z in range(a, a + b)
                if (1 << i, (1 << i) | (1 << z)) in edges
                and (1 << z, (1 << i) | (1 << z)) in edges]
    chosen = {(1 << i) | (1 << z) for i, z in selected}
    degree_sum = sum((u in chosen) + (v in chosen) for u, v in edges)
    row_degrees = [sum(i == j for i, z in selected) for j in range(a)]
    col_degrees = [sum(z == w for i, z in selected) for w in range(a, a + b)]
    E = len(selected)
    wedges = sum(math.comb(x, 2) for x in row_degrees + col_degrees)
    assert degree_sum <= (a + b) * E - wedges
    assert 2 * a * b * (wedges + E) >= (a + b) * E * E


def square_free(n, edges):
    for base in range(1 << n):
        free = [i for i in range(n) if not (base >> i) & 1]
        for i, j in itertools.combinations(free, 2):
            u, v = base | (1 << i), base | (1 << j)
            top = u | v
            if all(e in edges for e in ((base, u), (base, v), (u, top), (v, top))):
                return False
    return True


def exhaustive_2_by_2():
    a = b = 2
    _, _, _, arms, triples = data(a, b)
    terminals = tuple(edge for t in triples for edge in t[2:])
    assert len(arms) == len(terminals) == 8
    assignments = valid = equality = 0
    for arm_bits in range(1 << len(arms)):
        selected = {e for j, e in enumerate(arms) if (arm_bits >> j) & 1}
        upper = bound(a, b, selected)
        for terminal_bits in range(1 << len(terminals)):
            assignments += 1
            edges = selected | {e for j, e in enumerate(terminals)
                                if (terminal_bits >> j) & 1}
            if any(all(edge in edges for edge in t) for t in triples):
                continue
            valid += 1
            degree_sum = mixed_degree_sum(a, b, edges)
            assert degree_sum <= upper
            check_bipartite_moment(a, b, edges)
            equality += degree_sum == upper
    return dict(assignments=assignments, square_free_assignments=valid,
                equality_assignments=equality)


def equality_constructions():
    total = 0
    sizes = []
    for a in range(1, 5):
        for b in range(1, 5):
            if a + b > 5 or a * b > 6:
                continue
            left, _, _, arms, triples = data(a, b)
            count = 1 << len(arms)
            for bits in range(count):
                edges = {e for j, e in enumerate(arms) if (bits >> j) & 1}
                upper = bound(a, b, edges)
                edges.update((0, 1 << i) for i in left)
                for lower1, lower2, terminal1, terminal2 in triples:
                    edges.add(terminal1)
                    if lower1 not in edges or lower2 not in edges:
                        edges.add(terminal2)
                assert square_free(a + b, edges)
                assert mixed_degree_sum(a, b, edges) == upper
                total += 1
            sizes.append(dict(a=a, b=b, cross_arm_assignments=count))
    return dict(total=total, sizes=sizes)


def general_link_q3():
    n = 3
    all_edges = tuple((x, x | (1 << i)) for x in range(1 << n)
                      for i in range(n) if not (x >> i) & 1)
    valid = equality = 0
    for bits in range(1 << len(all_edges)):
        edges = {e for j, e in enumerate(all_edges) if (bits >> j) & 1}
        if not square_free(n, edges):
            continue
        valid += 1
        link = {(i, j) for i, j in itertools.combinations(range(n), 2)
                if (1 << i, (1 << i) | (1 << j)) in edges
                and (1 << j, (1 << i) | (1 << j)) in edges}
        chosen = {(1 << i) | (1 << j) for i, j in link}
        lhs = sum((u in chosen) + (v in chosen) for u, v in edges)
        degrees = [sum(v in edge for edge in link) for v in range(n)]
        triangles = int(len(link) == 3)
        rhs = n * len(link) - sum(math.comb(d, 2) for d in degrees) + triangles
        assert lhs <= rhs
        equality += lhs == rhs
    return dict(assignments=1 << len(all_edges),
                square_free_assignments=valid, equality_assignments=equality)


def regular_deficits():
    for r in range(1, 101):
        d, n = 2 * r + 1, 3 * r + 1
        assert 2 * (d * r * d) - d * r * (n + 2) == d * r * (r - 1)
        T = d * r * (r - 1) // 2
        assert d * math.comb(n - 1, 2) - T == d * r * (4 * r - 1)
        assert math.comb(d, 2) * (d - 1) + d * r * (d - 2) == d * r * (4 * r - 1)
        assert 3 * math.comb(d, 3) - T - d * r * r == T
    return dict(checked_r_values=100)


def main():
    result = dict(exhaustive_2_by_2=exhaustive_2_by_2(),
                  equality_constructions=equality_constructions(),
                  general_link_q3=general_link_q3(),
                  regular_deficits=regular_deficits())
    canonical = json.dumps(result, sort_keys=True, separators=(",", ":"))
    receipt = dict(status="PASS", command="python3 w33-research/geodesics/check_mixed_pair_barrier.py",
                   result=result, result_sha256=hashlib.sha256(canonical.encode()).hexdigest())
    destination = Path(__file__).with_name("mixed-pair-barrier-checks.json")
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
