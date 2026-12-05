#!/usr/bin/env python3
"""Replay normalized complete Sidon graph searches and exact even-order correlations."""
from itertools import product
import json


def maps_of_order(n):
    """Enumerate f(0)=0 using only ordered-difference injectivity."""
    q = n-1
    used = [set() for _ in range(q)]
    values = [0]
    count = 0
    witness = None
    def visit():
        nonlocal count, witness
        j = len(values)
        if j == q:
            count += 1
            if witness is None:
                witness = list(values)
            return
        for value in range(n):
            updates = [(lag, difference)
                       for i, previous in enumerate(values)
                       for lag, difference in (((j-i) % q, (value-previous) % n),
                                               ((i-j) % q, (previous-value) % n))]
            if len(set(updates)) != len(updates) or any(d in used[a] for a, d in updates):
                continue
            for a, d in updates:
                used[a].add(d)
            values.append(value)
            visit()
            values.pop()
            for a, d in updates:
                used[a].remove(d)
    visit()
    return {"n": n, "normalized_maps": count, "first": witness}


def multiplicity_candidates(m):
    """Enumerate possible image multiplicities with the singleton at zero."""
    n = 2*m
    found = []
    for tail in product((0, 1), repeat=m-1):
        base = [0] + [i+m*t for i,t in enumerate(tail,1)]
        counts = [0]*n
        for v in base:
            counts[v] = 1 if v == 0 else 2
        corr = [sum(c*counts[(y+r) % n] for y,c in enumerate(counts)) for r in range(n)]
        want = [4*m-3 if r == 0 else 0 if r == m else 2*m-2 for r in range(n)]
        if corr == want:
            found.append(base)
    return {"n": n, "transversals": 2**(m-1), "consistent": len(found), "first": found[:1]}


def direct_examples():
    result = []
    for n, f in [(2,[0]),(4,[0,1,1]),(6,[0,1,-1,-1,1])]:
        q = len(f)
        rows = [[(f[(x+a) % q]-f[x]) % n for x in range(q)] for a in range(1,q)]
        assert all(len(set(row)) == q and n//2 not in row for row in rows)
        result.append({"n": n, "f": f, "derivatives": rows})
    return result


if __name__ == "__main__":
    maps = [maps_of_order(n) for n in range(2,11)]
    assert [r["n"] for r in maps if r["normalized_maps"]] == [2,3,4,5,6,7]
    mult = [multiplicity_candidates(m) for m in range(1,15)]
    assert [r["n"] for r in mult if r["consistent"]] == [2,4,6]
    print(json.dumps({"normalized_exact_maps": maps, "even_multiplicity_search": mult,
                      "explicit_even_examples": direct_examples()}, indent=2))
