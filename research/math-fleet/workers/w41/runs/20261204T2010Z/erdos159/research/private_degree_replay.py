#!/usr/bin/env python3
"""Separate integer replay of saved trim certificates and pointwise accounting."""

import datetime as dt
import hashlib
import itertools
import json
import sys
import time
from pathlib import Path


def vertices(mask):
    return [v for v in range(mask.bit_length()) if mask & (1 << v)]


def adjacency(n, edges):
    g = [0] * n
    for u, v in edges:
        assert 0 <= u < v < n
        assert not (g[u] & (1 << v))
        g[u] |= 1 << v
        g[v] |= 1 << u
    return g


def partition_cliques(g, mask):
    original, used, result = mask, 0, []
    while used != original:
        available = original & ~used
        part = 0
        while available:
            scores = [(-(g[v] & available).bit_count(), v) for v in vertices(available)]
            v = min(scores)[1]
            part |= 1 << v
            used |= 1 << v
            available &= g[v]
        result.append(part)
    return result


def replay_certificate(g, cert):
    assert cert["status"] == "EXACT"
    alpha, I = cert["alpha"], cert["independent_witness"]
    assert I.bit_count() == alpha
    assert all(not (g[u] & I) for u in vertices(I))
    trace, pos = cert["upper_bound_trace"], 0
    def replay(mask, chosen):
        nonlocal pos
        assert pos < len(trace)
        action = trace[pos]
        pos += 1
        if action == "0":
            cover = partition_cliques(g, mask)
            union = 0
            for part in cover:
                assert not (union & part)
                union |= part
                members = vertices(part)
                assert all(g[u] & (1 << v) for u, v in itertools.combinations(members, 2))
            assert union == mask and chosen + len(cover) <= alpha
            return
        assert action == "1" and mask
        v = min([(-(g[x] & mask).bit_count(), x) for x in vertices(mask)])[1]
        tail = mask & ~(1 << v)
        replay(tail & ~g[v], chosen + 1)
        replay(tail, chosen)
    replay((1 << len(g)) - 1, 0)
    assert pos == len(trace)
    return pos


def independent_masks(g, alpha):
    found = []
    def visit(mask, chosen):
        if chosen.bit_count() == alpha:
            assert all(not (g[u] & chosen) for u in vertices(chosen))
            found.append(chosen)
            return
        if chosen.bit_count() + len(partition_cliques(g, mask)) < alpha:
            return
        # Reverse the tie order relative to the original enumeration.
        v = max(vertices(mask), key=lambda x: ((g[x] & mask).bit_count(), x))
        tail = mask & ~(1 << v)
        visit(tail & ~g[v], chosen | (1 << v))
        visit(tail, chosen)
    visit((1 << len(g)) - 1, 0)
    assert len(found) == len(set(found))
    return sorted(found)


def fibers(g, I):
    P = {v: [] for v in vertices(I)}
    for q in range(len(g)):
        if I & (1 << q):
            continue
        trace = g[q] & I
        assert trace
        if trace.bit_count() == 1:
            P[trace.bit_length() - 1].append(q)
    return P


def check_profile(g, alpha, expected):
    sets = independent_masks(g, alpha)
    data = [(I, fibers(g, I)) for I in sets]
    best = max(sum(bool(P) for P in ps.values()) for _, ps in data)
    primary = [(I, ps) for I, ps in data if sum(bool(P) for P in ps.values()) == best]
    assert len(sets) == expected["maximum_sets"]
    assert best == expected["primary_score"] and len(primary) == expected["primary_optimal_sets"]
    degrees = [x.bit_count() for x in g]
    minima, checks, rep_choices = [], 0, 0
    primary_records = []
    for I, P in primary:
        J = [v for v in vertices(I) if P[v]]
        minima.append(min(degrees[v] for v in J))
        primary_records.append({"I": vertices(I), "positive_roots": J,
                                "positive_degrees": {str(v): degrees[v] for v in J},
                                "private_fibers": {str(v): P[v] for v in J}})
        for choice in itertools.product(*(P[v] for v in J)):
            reps = dict(zip(J, choice))
            R = sum(1 << p for p in choice)
            rep_choices += 1
            for v in J:
                low = [q for q in vertices(g[v]) if q not in P[v] and degrees[q] <= 2]
                high = [q for q in vertices(g[v]) if q not in P[v] and degrees[q] >= 3]
                representative_degree = (g[reps[v]] & R).bit_count()
                assert len(low) <= representative_degree
                assert degrees[v] == len(P[v]) + len(low) + len(high)
                assert degrees[v] <= degrees[reps[v]] + len(high)
                if degrees[v] >= 3:
                    assert any(degrees[q] >= 3 for q in vertices(g[v]))
                checks += 1
    assert min(minima) == expected["best_possible_positive_degree"]
    assert max(minima) == expected["worst_primary_set_minimum_positive_degree"]
    return {"maximum_sets": len(sets), "primary_sets": primary_records,
            "primary_score": best, "pointwise_degree_checks": checks,
            "representative_choices": rep_choices,
            "minimum_positive_degree_distribution": {str(d): minima.count(d) for d in sorted(set(minima))},
            "sorted_maximum_sets_sha256": hashlib.sha256("".join(str(I) + "\n" for I in sets).encode()).hexdigest()}


def component_sizes(g):
    unseen = set(range(len(g)))
    sizes = []
    while unseen:
        todo = [unseen.pop()]
        size = 0
        while todo:
            v = todo.pop()
            size += 1
            new = unseen.intersection(vertices(g[v]))
            unseen.difference_update(new)
            todo.extend(new)
        sizes.append(size)
    return sorted(sizes, reverse=True)


def main():
    directory = Path(__file__).resolve().parent
    source = Path(__file__).resolve()
    packet = directory / "private_degree_obstruction_results.json"
    start = time.monotonic()
    before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (source, packet)}
    data = json.loads(packet.read_text())
    assert data["status"] == "PASS"
    outputs = []
    for item in data["trims"]:
        assert item["all_edges_critical"] and not item["unresolved_edges"]
        q, n, alpha = item["prime"], item["vertices"], item["alpha"]
        points = item["point_coordinates"]
        reconstructed = [[u, v] for u in range(n) for v in range(u + 1, n)
                         if sum(x * y for x, y in zip(points[u], points[v])) % q == 0]
        assert reconstructed == item["original_edges"]
        g = adjacency(n, reconstructed)
        checked_nodes = replay_certificate(g, item["original_certificate"])
        deletion_count = 0
        for step in item["steps"]:
            u, v = step["edge"]
            assert g[u] & (1 << v)
            candidate = g.copy()
            candidate[u] &= ~(1 << v)
            candidate[v] &= ~(1 << u)
            result = step["result"]
            if step["action"] == "DELETE_PRESERVING_ALPHA":
                assert result["alpha"] == alpha
                checked_nodes += replay_certificate(candidate, result)
                g = candidate
                deletion_count += 1
            elif step["action"] == "KEEP_CRITICAL_EDGE":
                D = result["independent_witness"]
                assert D.bit_count() == alpha + 1
                assert all(not (candidate[x] & D) for x in vertices(D))
            else:
                raise AssertionError("This completed packet should contain no time-limited probes")
        assert g == adjacency(n, item["final_edges"])
        assert all((g[u] & g[v]).bit_count() <= 1 for u in range(n) for v in range(u))
        checked_nodes += replay_certificate(g, item["final_certificate"])
        assert len(item["critical_edge_witnesses"]) == len(item["final_edges"])
        covered = set()
        for row in item["critical_edge_witnesses"]:
            u, v = row["edge"]
            D = row["witness"]
            assert D.bit_count() == alpha + 1
            assert [[x, y] for x, y in item["final_edges"] if D & (1 << x) and D & (1 << y)] == [[u, v]]
            covered.add((u, v))
        assert covered == {tuple(e) for e in item["final_edges"]}
        output = {"prime": q, "vertices": n, "alpha": alpha, "final_edges": len(item["final_edges"]),
                  "components": component_sizes(g), "deletions": deletion_count,
                  "upper_certificate_nodes_replayed": checked_nodes,
                  "critical_edges_checked": len(covered),
                  "profile": check_profile(g, alpha, item["private_profile"])}
        outputs.append(output)
        print(json.dumps({"prime": q, "status": "PASS", "pointwise_checks": output["profile"]["pointwise_degree_checks"],
                          "minimum_positive_degree_distribution": output["profile"]["minimum_positive_degree_distribution"]}, sort_keys=True), flush=True)
    after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (source, packet)}
    assert before == after
    result = {"status": "PASS", "source_and_packet_sha256": before, "source_unchanged": True,
              "command_argv": [sys.executable, str(source)], "cwd": str(Path.cwd()),
              "python_version": sys.version, "elapsed_seconds": time.monotonic() - start,
              "finished_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(), "trims": outputs,
              "lean_execution": False, "root_theorem_complete": False,
              "scope": "Separate exact certificate replay and private-optimum enumeration; not a third-party review"}
    (directory / "private_degree_replay_results.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "elapsed_seconds": result["elapsed_seconds"]}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
