"""Enumerate all candidate diameter graphs for a seventeen-site counterexample.

Only the Python standard library is required. Run from any directory.
Compare the output with independent JavaScript counts committed alongside it.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys


def covering_graphs(m):
    pairs = list(combinations(range(m), 2))
    index = {edge: i for i, edge in enumerate(pairs)}
    mask = [(1 << a) | (1 << b) for a, b in pairs]
    full = (1 << m) - 1

    def meet(e, f):
        a, b = e
        c, d = f
        return bool(set(e) & set(f)) or ((a < c < b) != (a < d < b))

    later = [
        {j for j in range(i + 1, len(pairs)) if meet(e, pairs[j])}
        for i, e in enumerate(pairs)
    ]
    transforms = []
    for shift in range(m):
        for sign in [1, -1]:
            def rot(v):
                return (shift + sign * v) % m
            transforms.append([
                index[tuple(sorted((rot(a), rot(b))))] for a, b in pairs
            ])
    seen = set()
    counts = Counter()
    retained = []

    def cover(edges):
        if not edges:
            return 0
        return 1 + min(cover([i for i in edges if v not in pairs[i]])
                       for v in pairs[edges[0]])

    def visit(chosen, available, touched):
        if touched == full:
            counts["labelled"] += 1
            if chosen not in seen:
                images = {tuple(sorted(perm[i] for i in chosen)) for perm in transforms}
                seen.update(images)
                counts["orbits"] += 1
                tau = cover(chosen)
                if 4 <= tau <= 6:
                    retained.append(min(images))
        if len(chosen) == 10:
            return
        possible = touched
        for i in available:
            possible |= mask[i]
        if possible != full:
            return
        for i in sorted(available):
            visit(chosen + (i,), available & later[i], touched | mask[i])

    visit((), set(range(len(pairs))), 0)
    return pairs, retained, counts


def analyse(m, pairs, graph, *, domains=None, strong=False):
    index = {edge: i for i, edge in enumerate(pairs)}

    def edge(x, y):
        return index[tuple(sorted((x, y)))]

    if domains is None:
        domains = [{8} if i in graph else set(range(1, 8)) for i in range(len(pairs))]
    else:
        domains = [set(d) for d in domains]
    arcs = []
    for a, b in pairs:
        for direction in [1, -1]:
            arc = []
            x = (a + direction) % m
            while x != b:
                arc.append((edge(x, a), edge(x, b)))
                x = (x + direction) % m
            if arc:
                arcs.append(arc)

    def sign(a, b):
        return (a > b) - (a < b)

    while True:
        changed = False
        for arc in arcs:
            signs = []
            for i, j in arc:
                a, b = domains[i], domains[j]
                options = set()
                if min(a) < max(b):
                    options.add(-1)
                if a & b:
                    options.add(0)
                if max(a) > min(b):
                    options.add(1)
                signs.append(options)
            feasible = [set() for _ in arc]
            for before in range(len(arc) + 1):
                for zero in [0, 1]:
                    if before + zero > len(arc):
                        continue
                    word = [-1] * before + [0] * zero + [1] * (len(arc) - before - zero)
                    if all(s in opts for s, opts in zip(word, signs)):
                        for opts, s in zip(feasible, word):
                            opts.add(s)
            if not feasible[0]:
                return "bisector"
            for (i, j), valid in zip(arc, feasible):
                old_a, old_b = domains[i], domains[j]
                a = {x for x in old_a if any(sign(x, y) in valid for y in old_b)}
                b = {y for y in old_b if any(sign(x, y) in valid for x in a)}
                if not a or not b:
                    return "sign"
                changed |= (a != old_a or b != old_b)
                domains[i], domains[j] = a, b
        for v in range(m):
            incident = [edge(v, t) for t in range(m) if t != v]
            for rank in range(1, 8):
                fixed = sum(domains[i] == {rank} for i in incident)
                if fixed > 2:
                    return "pin"
                if fixed == 2:
                    for i in incident:
                        if len(domains[i]) > 1 and rank in domains[i]:
                            domains[i].remove(rank)
                            changed = True
        if strong:
            for x in range(m):
                inc = [edge(x, y) for y in range(m) if x != y and domains[edge(x, y)] != {8}]
                mask = {i: sum(1 << (r-1) for r in domains[i]) for i in inc}
                for bank in range(1, 127):
                    forced = sum(not (mask[i] & ~bank) for i in inc)
                    capacity = 2 * bank.bit_count()
                    if forced > capacity:
                        return "hall"
                    if forced == capacity:
                        for i in inc:
                            if (mask[i] & bank) and (mask[i] & ~bank):
                                domains[i] = {r for r in domains[i] if not (bank & (1 << (r-1)))}
                                mask[i] &= ~bank
                                changed = True
        if not changed:
            break

    circles = []
    for j, k in pairs:
        for c, d in pairs:
            if len({j, k, c, d}) < 4 or ((j < c < k) != (j < d < k)):
                continue
            four = [domains[edge(u, v)] for u, v in [(j,c), (k,c), (j,d), (k,d)]]
            if any(len(q) != 1 for q in four):
                continue
            a, b, u, v = [next(iter(q)) for q in four]
            if a == u and b == v:
                return "same"
            if a == v and b == u:
                points = {j, k, c, d}
                while True:
                    merged = next((i for i in reversed(range(len(circles)))
                                   if len(circles[i] & points) >= 3), None)
                    if merged is None:
                        break
                    points.update(circles.pop(merged))
                circles.append(points)
    cutoff = 11 if strong else 13
    if any(len(c) >= cutoff for c in circles):
        return "circle" + str(cutoff)
    return domains if strong else "open"


def main():
    expected = json.loads(Path(__file__).with_name("expected.json").read_text())
    orders = list(map(int, sys.argv[1:])) or list(range(7, 16))
    for m in orders:
        pairs, graphs, counts = covering_graphs(m)
        verdict = Counter(analyse(m, pairs, g) for g in graphs)
        result = {"labelled": counts["labelled"], "orbits": counts["orbits"],
                  "retained": len(graphs), "outcomes": dict(verdict)}
        assert result == expected[str(m)], (m, result, expected[str(m)])
        print(m, json.dumps(result, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
