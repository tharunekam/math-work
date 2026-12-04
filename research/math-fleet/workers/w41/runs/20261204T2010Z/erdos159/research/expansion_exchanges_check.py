#!/usr/bin/env python3
"""Exact finite checks for the saved expansion/exchange hand arguments."""

import argparse
import datetime as dt
import hashlib
import itertools
import json
import sys
import time
from collections import defaultdict
from pathlib import Path

import lex_private_check as lex

base = lex.base


def choose2(n):
    return n * (n - 1) // 2


def induced(adj, vertices):
    labels = list(base.bits(vertices))
    return base.graph(len(labels), [(i, j) for i, u in enumerate(labels)
                                  for j, v in enumerate(labels[:i])
                                  if adj[u] & (1 << v)])


class Checker:
    def __init__(self):
        self.counts = defaultdict(int)

    def boundary(self, adj, I, other):
        a = I.bit_count()
        A, B = I & ~other, other & ~I
        t = A.bit_count()
        assert t == B.bit_count() and t > 0
        assert base.independent(adj, B)
        neighbors = 0
        for b in base.bits(B):
            neighbors |= adj[b]
        assert neighbors & I == A
        W = neighbors & ~I & ~B
        rows = {x: (adj[x] & B).bit_count() for x in base.bits(A)}
        mult = {w: (adj[w] & B).bit_count() for w in base.bits(W)}
        traces = {w: (adj[w] & I).bit_count() for w in base.bits(W)}
        s_B = sum((adj[b] & I).bit_count() for b in base.bits(B))
        E = sum(mult.values())
        L = choose2(t) - sum(choose2(d) for d in rows.values())
        assert L >= 0
        assert sum(choose2(q) for q in mult.values()) <= L
        assert W.bit_count() >= E - L
        assert W.bit_count() * (E + 2 * L) >= E * E
        assert E == sum(adj[b].bit_count() - (adj[b] & I).bit_count()
                        for b in base.bits(B))
        tau = sum((adj[b] & adj[w] & I).bit_count()
                  for b in base.bits(B) for w in base.bits(adj[b] & W))
        weighted = sum(traces[w] * mult[w] for w in mult)
        assert tau <= s_B
        assert weighted <= a * t - s_B + tau
        if base.triangle_free(adj):
            assert tau == 0
        assert (B | neighbors).bit_count() == 2 * t + W.bit_count()
        for r in range(2, a + 2):
            low = sum(k < r for k in traces.values())
            assert r * W.bit_count() - (r - 1) * low <= weighted
            self.counts["boundary_threshold_checks"] += 1
        self.counts["ordered_neutral_exchanges"] += 1
        self.counts["nonempty_exchange_boundaries"] += bool(W)

    def graph(self, adj):
        assert base.c4_free(adj)
        alpha, winners = base.maximum_independent_sets(adj)
        profiles = {I: lex.profile(adj, I) for I in winners}
        best_primary = max(p["score"][0] for p in profiles.values())
        self.counts["graphs"] += 1
        self.counts["maximum_independent_sets"] += len(winners)
        for I, p in profiles.items():
            for other in winners:
                if other != I:
                    self.boundary(adj, I, other)
            if p["score"][0] != best_primary:
                continue
            J, Z = p["positive"], p["zero"]
            j, z = J.bit_count(), Z.bit_count()
            zero_vertices = Z
            all_positive, mixed_two, mixed_high = [], [], []
            mixed_pair_count = 0
            for q, S in p["supports"].items():
                x, y = (S & J).bit_count(), (S & Z).bit_count()
                if x == 0:
                    zero_vertices |= 1 << q
                elif y == 0 and x >= 2:
                    all_positive.append(q)
                elif x and y:
                    mixed_pair_count += x * y
                    if x + y == 2:
                        mixed_two.append(q)
                    else:
                        mixed_high.append(q)
            actual_zero_alpha, _ = base.maximum_independent_sets(induced(adj, zero_vertices))
            assert actual_zero_alpha == z
            assert mixed_pair_count <= j * z
            assert len(mixed_two) + 2 * len(mixed_high) <= j * z
            self.counts["primary_optimal_sets"] += 1
            self.counts["mixed_high_vertices"] += len(mixed_high)
            roots = list(base.bits(J))
            for selected in itertools.product(*(list(base.bits(p["private"][v])) for v in roots)):
                R = sum(1 << x for x in selected)
                e = sum((adj[x] & R).bit_count() for x in selected) // 2
                s = p["singles"].bit_count()
                private_count = sum(P.bit_count() for P in p["private"].values())
                assert private_count == 2 * j - s
                assert len(adj) == (zero_vertices.bit_count() + j + private_count
                                    + len(all_positive) + len(mixed_two) + len(mixed_high))
                assert len(all_positive) + len(mixed_two) <= s + 3 * e
                assert len(adj) <= zero_vertices.bit_count() + 3 * j + 3 * e + len(mixed_high)
                self.counts["representative_choices"] += 1


def affine_witness(prime):
    p = prime
    assert p >= 2 and all(p % d for d in range(2, p))
    points = [(x, y) for x in range(p) for y in range(p)]
    index = {point: i for i, point in enumerate(points)}
    origin = index[(0, 0)]
    lines = [("slope", m, b) for m in range(p) for b in range(1, p)]
    lines += [("vertical", c) for c in range(1, p)]
    assert len(lines) == p * p - 1
    special = ("vertical", 0)
    lines.append(special)
    a, t = p * p, p * p - 1
    line_ids = list(range(a, 2 * a))
    distinguished = line_ids[-1]
    incidence = []
    for line_id, line in zip(line_ids, lines):
        for (x, y), point_id in index.items():
            hit = x == line[1] if line[0] == "vertical" else (y - line[1] * x - line[2]) % p == 0
            if hit:
                incidence.append((point_id, line_id))
    adj = base.graph(2 * a, incidence)
    assert base.c4_free(adj) and base.triangle_free(adj)
    I = (1 << a) - 1
    A = I & ~(1 << origin)
    B = sum(1 << w for w in line_ids[:-1])
    K = adj[distinguished] & A
    assert K.bit_count() == p - 1
    assert all((adj[w] & I).bit_count() == p for w in line_ids)
    assert all((adj[x] & B).bit_count() == p for x in base.bits(A))
    assert all((adj[b] & K).bit_count() <= 1 for b in base.bits(B))

    # Explicitly find and verify a perfect matching in the regular A--B part.
    matched_point = {}
    def augment(line_id, seen):
        for x in base.bits(adj[line_id] & A):
            if x in seen:
                continue
            seen.add(x)
            if x not in matched_point or augment(matched_point[x], seen):
                matched_point[x] = line_id
                return True
        return False
    for b in base.bits(B):
        assert augment(b, set())
    matching = [(x, w) for x, w in sorted(matched_point.items())] + [(origin, distinguished)]
    assert len(matching) == a
    assert len({u for edge in matching for u in edge}) == 2 * a
    assert all(adj[u] & (1 << v) for u, v in matching)
    assert base.independent(adj, I)

    # The matching gives alpha<=a, and I gives alpha>=a, without exponential search.
    D = (1 << origin) | sum(1 << w for w in line_ids)
    assert D.bit_count() == a + 1
    sole_edges = [(u, v) for u, v in incidence if D & (1 << u) and D & (1 << v)]
    assert sole_edges == [(origin, distinguished)]
    assert (I & ~D).bit_count() == t == p * p - 1
    avoiding = [b for b in base.bits(B) if not (adj[b] & K)]
    assert len(avoiding) == p - 1
    union = 0
    for b in avoiding:
        trace = adj[b] & I
        assert not (trace & union)
        union |= trace
    assert union == A & ~K
    assert adj[origin].bit_count() == 1
    return {"prime": p, "vertices": 2 * a, "alpha": a, "edges": len(incidence),
            "witness_removed_roots": t, "all_outside_supports": p,
            "minimum_degree": min(x.bit_count() for x in adj),
            "critical_edge": [origin, distinguished], "matching": matching,
            "point_coordinates": points, "line_equations": lines,
            "critical_certificate": list(base.bits(D)),
            "scope": "One critical edge, not an all-edges-critical or hard-case example"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=6)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    start = time.monotonic()
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    paths = [Path(__file__).resolve(), Path(lex.__file__).resolve(), Path(base.__file__).resolve()]
    before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    checker = Checker()
    def visit(adj):
        if adj:
            checker.graph(adj)
        if len(adj) < args.max_n:
            for child in base.extensions(adj):
                visit(child)
    visit(())
    examples = [affine_witness(p) for p in (2, 3, 5, 7)]
    after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    assert before == after
    result = {"status": "PASS", "scope": "Exact finite supporting checks only",
              "command_argv": [sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]],
              "cwd": str(Path.cwd()), "python_version": sys.version,
              "started_at_utc": started, "finished_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
              "elapsed_seconds": time.monotonic() - start, "max_exhaustive_order": args.max_n,
              "source_sha256_before": before, "source_sha256_after": after,
              "source_unchanged": True, "counts": dict(checker.counts),
              "affine_examples": examples, "lean_execution": False,
              "minimal_counterexample_exists": None, "real_power_implications_tested": False,
              "official_checker_execution": False, "root_theorem_complete": False}
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "counts": result["counts"],
                      "affine_primes": [x["prime"] for x in examples],
                      "elapsed_seconds": result["elapsed_seconds"]}, sort_keys=True))


if __name__ == "__main__":
    main()
