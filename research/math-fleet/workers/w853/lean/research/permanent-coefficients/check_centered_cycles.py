#!/usr/bin/env python3
"""Independent integer check of fixed-slot cancellation and the cycle graph sum."""
from functools import lru_cache
from itertools import permutations, product
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def cycles(p):
    result = []
    unseen = set(range(len(p)))
    while unseen:
        v = min(unseen)
        cycle = []
        while v in unseen:
            unseen.remove(v)
            cycle.append(v)
            v = p[v]
        result.append(tuple(cycle))
    return tuple(result)


def sign(p):
    return (-1) ** sum(v > w for i, v in enumerate(p) for w in p[i+1:])


def matrix(n, mode):
    A = [[(i+2)*(j+4) + (2*i+j*(j+1)+1) % 7 - 9 for j in range(n)]
         for i in range(n)]
    if n and mode in ("row", "both"):
        for r in A:
            r[-1] = -sum(r[:-1])
    if n and mode in ("column", "both"):
        A[-1] = [-sum(A[i][j] for i in range(n-1)) for j in range(n)]
    return A


def direct_assignments(n, p):
    return [f for f in product(range(n), repeat=len(p))
            if all(f[v] == f[i] for i, v in enumerate(p))]


def edge_assignments(n, partition):
    k = sum(map(len, partition))
    for label in product(range(n), repeat=len(partition)):
        values = [None] * k
        for i, cycle in enumerate(partition):
            for edge in cycle:
                values[edge] = label[i]
        yield tuple(values)


def check(n, k, mode):
    A = matrix(n, mode)
    perms = list(permutations(range(k)))
    fixed_label = {p: direct_assignments(n, p) for p in perms}
    graph_label = {p: list(edge_assignments(n, cycles(p))) for p in perms}
    fixedpoint = {p: any(i == j for i, j in enumerate(p)) for p in perms}
    for p in perms:
        assert sorted(fixed_label[p]) == sorted(graph_label[p])
    @lru_cache(maxsize=None)
    def weight(f, g):
        return math.prod(A[i][j] for i, j in zip(f, g))
    injection_sum = sum(weight(f, g) for f in permutations(range(n), k)
                        for g in permutations(range(n), k))
    all_sum = derangement_sum = fixed_pairs = 0
    nonzero_fixed_pairs = nonzero_fixed_left_only = nonzero_fixed_right_only = 0
    nonzero_derangement_pairs = 0
    for p, q in product(perms, repeat=2):
        direct = sum(weight(f, g) for f in fixed_label[p] for g in fixed_label[q])
        graph = sum(weight(f, g) for f in graph_label[p] for g in graph_label[q])
        assert direct == graph
        signed = sign(p)*sign(q)*graph
        all_sum += signed
        if fixedpoint[p] or fixedpoint[q]:
            fixed_pairs += 1
            nonzero_fixed_pairs += graph != 0
            if fixedpoint[p] and not fixedpoint[q]:
                nonzero_fixed_left_only += graph != 0
            if fixedpoint[q] and not fixedpoint[p]:
                nonzero_fixed_right_only += graph != 0
        else:
            derangement_sum += signed
            nonzero_derangement_pairs += graph != 0
        if (fixedpoint[p] and mode in ("column","both")) or (fixedpoint[q] and mode in ("row","both")):
            assert graph == 0
    assert all_sum == injection_sum
    if mode == "both":
        assert derangement_sum == injection_sum
    return dict(n=n, k=k, mode=mode, pairs=len(perms)**2, fixed_pairs=fixed_pairs,
                nonzero_fixed_pairs=nonzero_fixed_pairs,
                nonzero_fixed_left_only=nonzero_fixed_left_only,
                nonzero_fixed_right_only=nonzero_fixed_right_only,
                nonzero_derangement_pairs=nonzero_derangement_pairs,
                injection_sum=injection_sum, derangement_sum=derangement_sum)


def sha(name):
    return hashlib.sha256((ROOT/name).read_bytes()).hexdigest()


cases = [check(n, k, mode) for n in range(5) for k in range(5)
         for mode in ("raw", "row", "column", "both")]
assert any(c["mode"] == "row" and c["nonzero_fixed_left_only"] for c in cases)
assert any(c["mode"] == "column" and c["nonzero_fixed_right_only"] for c in cases)
assert any(c["mode"] == "both" and c["k"]>c["n"] and c["nonzero_derangement_pairs"]
           for c in cases)
items = (("FixedPointCentering","centered_fixed_point_contraction"),
         ("CycleIncidence","cycle_incidence_contraction"),
         ("CenteredDerangementCycles","centered_derangement_cycles"))
hashes = {}
for stem, name in items:
    source = (ROOT/(stem+".lean")).read_text()
    expected = (ROOT/(stem+"Expected.lean")).read_text().split("def W853Expected : Prop :=", 1)[1]
    bind, typ = source.split("theorem "+name+" ",1)[1].split(" := by",1)[0].split(" :\n",1)
    assert ("∀ "+bind+",\n"+typ).split() == expected.split()
    for f in (stem+".lean",stem+"Expected.lean"):
        hashes[f]=sha(f)
combined = (ROOT/"CenteredDerangementCycles.lean").read_text()
assert combined.startswith((ROOT/"SignedInjectionExpansion.lean").read_text())
for stem,_ in items[:2]:
    body = (ROOT/(stem+".lean")).read_text().split("namespace MathFleet.W853\n",1)[1]
    assert body in combined
print(json.dumps({"hashes":hashes,"exact_type_text":True,"component_sources_preserved":True,
                  "cases":cases}, indent=2))
