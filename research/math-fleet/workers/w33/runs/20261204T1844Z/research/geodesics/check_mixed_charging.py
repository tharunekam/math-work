"""Finite checks of the mixed-four-set charging inequality.

Constructs square-free graphs with lossless first three layers, chooses the
fourth layer independently on each four-set, then deletes edges to exercise
all earlier-defect error terms. All calculations are exact integers.
"""
import hashlib
import itertools
import json
import math
import random
from pathlib import Path


def f(r):
    s = r // 2
    return s * s if r % 2 else s * (s - 1)


def H(d):
    r = d // 2
    return d * f(r) if d % 2 else (r * (f(r) + f(r-1)) if r else 0)


def defect(edges, s, i, j):
    first_i, first_j = (s, i) in edges, (s, j) in edges
    route_i = first_i and (s | (1 << i), j) in edges
    route_j = first_j and (s | (1 << j), i) in edges
    assert not (route_i and route_j), (s, i, j)
    return int((first_i or first_j) and not (route_i or route_j))


def first_three(m, d, rng):
    A = set(range(d))
    T = {(a, b) if rng.randrange(2) else (b, a)
         for a, b in itertools.combinations(range(d), 2)}
    neighbors = {i: [j for j in range(m) if j not in A or (i, j) in T]
                 for i in A}
    local = {i: {(a, b) if rng.randrange(2) else (b, a)
                 for a, b in itertools.combinations(neighbors[i], 2)} for i in A}
    edges = {(0, i) for i in A}
    edges.update((1 << i, j) for i in A for j in neighbors[i])
    for a, b in itertools.combinations(range(m), 2):
        if a not in A and b not in A:
            continue
        i, j = (b, a) if a not in A or (b in A and (b, a) in T) else (a, b)
        s = (1 << a) | (1 << b)
        for k in range(m):
            if k in (a, b):
                continue
            if k not in neighbors[i] or (j, k) in local[i]:
                edges.add((s, k))
    return edges


def add_optimal_fourth(m, edges, rng):
    edges = set(edges)
    for quad in itertools.combinations(range(m), 4):
        top = sum(1 << i for i in quad)
        best = 99
        choices = []
        for bits in range(16):
            added = {(top ^ (1 << i), i) for k, i in enumerate(quad) if bits & (1 << k)}
            candidate = edges | added
            loss = 0
            ok = True
            for a, b in itertools.combinations(quad, 2):
                s = (1 << a) | (1 << b)
                i, j = [k for k in quad if k not in (a, b)]
                route_i = (s, i) in candidate and (s | (1 << i), j) in candidate
                route_j = (s, j) in candidate and (s | (1 << j), i) in candidate
                if route_i and route_j:
                    ok = False
                    break
                w = int((0, a) in edges and (1 << a, b) in edges)
                w += int((0, b) in edges and (1 << b, a) in edges)
                assert w <= 1
                if w:
                    loss += defect(candidate, s, i, j)
            if ok and loss < best:
                best, choices = loss, [added]
            elif ok and loss == best:
                choices.append(added)
        edges |= rng.choice(choices)
    return edges


def check(m, edges):
    A = {i for i in range(m) if (0, i) in edges}
    C = set(range(m)) - A
    d, c = len(A), len(C)
    b0AA = sum(defect(edges, 0, a, b) for a, b in itertools.combinations(A, 2))
    b0AC = sum(defect(edges, 0, a, z) for a in A for z in C)
    b1AAA = sum(defect(edges, 1 << i, j, k) for i in A
                 for j, k in itertools.combinations(A-{i}, 2))
    b1AAC = sum(defect(edges, 1 << i, j, z) for i in A for j in A-{i} for z in C)
    D2 = 0
    for a, b in itertools.combinations(range(m), 2):
        s = (1 << a) | (1 << b)
        w = int((0, a) in edges and (1 << a, b) in edges)
        w += int((0, b) in edges and (1 << b, a) in edges)
        assert w <= 1
        for i, j in itertools.combinations(set(range(m))-{a, b}, 2):
            loss = defect(edges, s, i, j)
            if len({a, b, i, j} & A) == 3:
                D2 += w * loss
    if d < 3:
        assert D2 == 0
        return {"m": m, "d": d, "D2mixed": 0, "left": 0, "lower": 0, "score": 0}
    errors = c*(d-2)*b0AA + math.comb(d-1, 2)*b0AC + c*b1AAA + (d-2)*b1AAC
    # Complete partial root tournament canonically. Labels are actual edges.
    T = set()
    for a, b in itertools.combinations(sorted(A), 2):
        T.add((b, a) if (1 << b, a) in edges else (a, b))
    score = 0
    for z in C:
        for tr in itertools.combinations(A, 3):
            source = [i for i in tr if all((i, j) in T for j in tr if j != i)]
            if source:
                i = source[0]
                labels = [(((1 << i) | (1 << j)), z) in edges for j in tr if j != i]
                score += labels[0] == labels[1]
            else:
                score += not all((((1 << i) | (1 << j)), z) in edges
                                 for i, j in T if i in tr and j in tr)
    left, lower = D2+errors, c*H(d)
    assert left >= score >= lower, (m, d, left, score, lower)
    return {"m": m, "d": d, "D2mixed": D2, "b0AA": b0AA, "b0AC": b0AC,
            "b1AAA": b1AAA, "b1AAC": b1AAC, "left": left,
            "lower": lower, "score": score}


def main():
    rng = random.Random(860033)
    records = []
    for m in range(6, 10):
        for d in range(3, m):
            for trial in range(3):
                edges = add_optimal_fourth(m, first_three(m, d, rng), rng)
                for delete_rate in (0, 0.03, 0.15, 0.35):
                    kept = edges if not delete_rate else {e for e in sorted(edges)
                                                          if rng.random() >= delete_rate}
                    row = check(m, kept)
                    row.update({"initial_d": d, "trial": trial, "delete_rate": delete_rate})
                    if delete_rate == 0:
                        assert row["b0AA"] == row["b0AC"] == row["b1AAA"] == row["b1AAC"] == 0
                    records.append(row)
    return {"formal_verification": False, "seed": 860033,
            "graphs_checked": len(records),
            "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "checks": records}


if __name__ == "__main__":
    result = main()
    Path(__file__).with_name("mixed-charging-checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "checks"}, indent=2))
