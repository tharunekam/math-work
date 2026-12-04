#!/usr/bin/env python3
"""Check exact fixed-bipartite-union counterwitnesses on the literal Vega graph.

Usage: python3 check_fixed_union_witnesses.py fixed_union_witnesses.json
This checks eligibility only. It never asserts the paired obstruction hobs.
"""
import json
import sys
from fractions import Fraction

def adj(i, j):
    if i < 8 and j < 8:
        return 3 <= (j + 8 - i) % 8 <= 5
    if j < 8:
        return adj(j, i)
    if i < 8:
        t = j - 8
        return ((t in (0, 3) and i < 3) or
                (t in (1, 4) and 3 <= i < 6) or
                (t in (2, 5) and 6 <= i))
    t, u = i - 8, j - 8
    return ((t < 6 and u < 6 and ((t+1) % 6 == u or (u+1) % 6 == t)) or
            (t == 6 and u in (0, 2, 4, 7)) or (u == 6 and t in (0, 2, 4, 7)) or
            (t == 7 and u in (1, 3, 5, 6)) or (u == 7 and t in (1, 3, 5, 6)))

def main(path):
    obj = json.load(open(path, encoding="utf-8"))
    g = range(16)
    assert all(not adj(i,i) for i in g)
    assert all(adj(i,j) == adj(j,i) for i in g for j in g)
    edges = [(i,j) for i in g for j in range(i+1,16) if adj(i,j)]
    assert len(edges) == 41
    edge_masks = [(1<<i)|(1<<j) for i,j in edges]
    independent = {m for m in range(1<<16) if all(m&e != e for e in edge_masks)}
    assert len(independent) == 443
    unions = {i|j for i in independent for j in independent if i & j == 0}
    maximal = {u for u in unions if all(u & (1<<i) or u | (1<<i) not in unions for i in g)}
    assert len(maximal) == 133
    right = 65280
    rows = obj["maximal_union_witnesses"]
    deletions = obj["right_deletion_witnesses"]
    assert len(rows) == 132 and {r["union"] for r in rows} == maximal - {right}
    assert len(deletions) == 8
    assert {r["union"] for r in deletions} == {right^(1<<j) for j in range(8,16)}
    for row in rows:
        t,k = row["partition"]
        assert t in independent and k in independent and t & k == 0 and t|k == row["union"]
    regular = [1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1]
    assert sum(regular) == 62
    neighbors = [sum(1<<j for j in g if adj(i,j)) for i in g]
    minimum_degree_max = Fraction(1)
    for row in rows + deletions:
        raw, den = row["numerators"], row["denominator"]
        assert len(raw) == 16 and den > 0 and min(raw) >= 0 and sum(raw) == den
        # 99% raw + 1% regular, written with a single positive denominator.
        a, d = [6138*n+den*r for n,r in zip(raw,regular)], 6200*den
        mass = lambda mask: sum(a[i] for i in g if mask & (1<<i))
        assert min(a) > 0 and sum(a) == d
        assert all(5*mass(m) < 2*d for m in independent)
        assert 2*mass(255) <= d
        assert mass(38144) <= mass(27136)
        assert 80*max(a) < 17*d
        max_deg = max(mass(m) for m in neighbors)
        assert 40000*max_deg > 13601*d
        assert 25*2*sum(a[i]*a[j] for i,j in edges) > 4*d*d
        assert 2*mass(row["union"]) < d
        minimum_degree_max = min(minimum_degree_max,Fraction(max_deg,d))
    obstruction_unions = {r["union"] for r in rows + deletions}
    assert all(u == right or any(u & b == u for b in obstruction_unions) for u in unions)
    print("PASS: 41 edges, 443 independent sets, 133 maximal bipartite unions.")
    print("Every induced bipartite union other than the full right side has an exact")
    print("positive rational witness of mass < 1/2 under the checked conditions.")
    print("Witness count:",len(rows)+len(deletions))
    print("Minimum max-degree across witnesses:",minimum_degree_max)
    print("No witness of hobs is claimed.")

if __name__ == "__main__":
    main(sys.argv[1])
