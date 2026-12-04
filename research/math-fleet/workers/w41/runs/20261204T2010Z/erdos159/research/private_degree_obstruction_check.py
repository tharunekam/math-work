#!/usr/bin/env python3
"""Exact bounded polarity trims and private-degree profiles; no Lean claim."""

import argparse
import datetime as dt
import hashlib
import itertools
import json
import random
import sys
import time
from pathlib import Path


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def edges(adj):
    return [(u, v) for u in range(len(adj)) for v in bits(adj[u]) if u < v]


def independent(adj, mask):
    return all(not (adj[v] & mask) for v in bits(mask))


def c4_free(adj):
    return all((adj[u] & adj[v]).bit_count() <= 1
               for u in range(len(adj)) for v in range(u))


def polarity(prime):
    q = prime
    assert q >= 2 and all(q % d for d in range(2, q))
    points = [(1, x, y) for x in range(q) for y in range(q)]
    points += [(0, 1, x) for x in range(q)] + [(0, 0, 1)]
    adj = graph(len(points), [(u, v) for u in range(len(points)) for v in range(u)
                             if sum(x * y for x, y in zip(points[u], points[v])) % q == 0])
    assert c4_free(adj)
    return points, adj


def clique_cover(adj, mask):
    """Deterministic exact cover by cliques of the ORIGINAL graph."""
    cover = []
    while mask:
        clique, available = 0, mask
        while available:
            v = max(bits(available), key=lambda x: (adj[x] & available).bit_count())
            b = 1 << v
            clique |= b
            mask ^= b
            available &= adj[v]
        cover.append(clique)
    return cover


class FoundLarger(Exception):
    pass


def solve_exact(adj, known_witness=0, target=None, seconds=10):
    """Integer include/exclude search, recording a binary upper-bound proof."""
    start = time.monotonic()
    assert independent(adj, known_witness)
    best, witness, visits = known_witness.bit_count(), known_witness, 0
    trace = []

    def visit(mask, chosen):
        nonlocal best, witness, visits
        visits += 1
        if visits % 256 == 0 and time.monotonic() - start > seconds:
            raise TimeoutError
        cover = clique_cover(adj, mask)
        if chosen.bit_count() + len(cover) <= best:
            trace.append("0")
            return
        if not mask:
            best, witness = chosen.bit_count(), chosen
            trace.append("0")
            if target is not None and best >= target:
                raise FoundLarger
            return
        trace.append("1")
        v = max(bits(mask), key=lambda x: (adj[x] & mask).bit_count())
        b = 1 << v
        visit(mask & ~b & ~adj[v], chosen | b)
        visit(mask & ~b, chosen)

    try:
        visit((1 << len(adj)) - 1, 0)
    except FoundLarger:
        return {"status": "TARGET_WITNESS", "independent_witness": witness,
                "lower_bound": best, "search_nodes": visits,
                "elapsed_seconds": time.monotonic() - start}
    except TimeoutError:
        return {"status": "TIME_LIMIT", "independent_witness": witness,
                "lower_bound": best, "search_nodes": visits,
                "elapsed_seconds": time.monotonic() - start,
                "incomplete_trace_sha256": hashlib.sha256("".join(trace).encode()).hexdigest()}
    return {"status": "EXACT", "alpha": best, "independent_witness": witness,
            "upper_bound_trace": "".join(trace), "search_nodes": visits,
            "elapsed_seconds": time.monotonic() - start}


def verify_upper_certificate(adj, cert):
    """Replay all branches; explicitly validate every integer clique cover."""
    assert cert["status"] == "EXACT"
    bound = cert["alpha"]
    witness = cert["independent_witness"]
    assert witness.bit_count() == bound and independent(adj, witness)
    trace = cert["upper_bound_trace"]
    cursor = 0

    def visit(mask, chosen_size):
        nonlocal cursor
        assert cursor < len(trace)
        kind = trace[cursor]
        cursor += 1
        if kind == "0":
            cover = clique_cover(adj, mask)
            union = 0
            for C in cover:
                assert not (union & C)
                assert all(C & ~(1 << v) & ~adj[v] == 0 for v in bits(C))
                union |= C
            assert union == mask
            assert chosen_size + len(cover) <= bound
            return
        assert kind == "1" and mask
        v = max(bits(mask), key=lambda x: (adj[x] & mask).bit_count())
        b = 1 << v
        visit(mask & ~b & ~adj[v], chosen_size + 1)
        visit(mask & ~b, chosen_size)

    visit((1 << len(adj)) - 1, 0)
    assert cursor == len(trace)
    return cursor


def profile(adj, I):
    private = {v: [] for v in bits(I)}
    for w in range(len(adj)):
        if I & (1 << w):
            continue
        S = adj[w] & I
        assert S
        if S.bit_count() == 1:
            private[next(bits(S))].append(w)
    positive = [v for v, P in private.items() if P]
    assert all(len(P) <= 2 for P in private.values())
    return private, positive


def all_maximum_profile(adj, alpha, seconds=45):
    start = time.monotonic()
    count, nodes, best_rho, best_count = 0, 0, -1, 0
    exists_degree, worst_set_degree = None, None
    exists_witness, worst_witness = None, None
    digest = hashlib.sha256()
    positive_union = 0
    degrees = [x.bit_count() for x in adj]
    eligible_high_roots = 0
    lower_examples = []

    def consume(I):
        nonlocal count, best_rho, best_count, exists_degree, worst_set_degree
        nonlocal exists_witness, worst_witness, positive_union, eligible_high_roots, lower_examples
        assert I.bit_count() == alpha and independent(adj, I)
        count += 1
        digest.update((str(I) + "\n").encode())
        private, positive = profile(adj, I)
        rho = len(positive)
        if rho < best_rho:
            return
        if rho > best_rho:
            best_rho, best_count = rho, 0
            exists_degree, worst_set_degree = None, None
            exists_witness, worst_witness = None, None
            positive_union, eligible_high_roots, lower_examples = 0, 0, []
        best_count += 1
        minimum = min((degrees[v] for v in positive), default=None)
        if minimum is not None:
            if exists_degree is None or minimum < exists_degree:
                exists_degree, exists_witness = minimum, I
            if worst_set_degree is None or minimum > worst_set_degree:
                worst_set_degree, worst_witness = minimum, I
        positive_union |= sum(1 << v for v in positive)
        for u in positive:
            if degrees[u] >= 3 and all(degrees[z] <= 2 for z in bits(adj[u])):
                eligible_high_roots += 1
                raise AssertionError("local positive-root degree lemma failed")
        if len(lower_examples) < 3:
            lower_examples.append({"I": I, "positive_roots": positive,
                                   "private_fibers": private, "minimum_positive_degree": minimum})

    def visit(mask, chosen):
        nonlocal nodes
        nodes += 1
        if nodes % 256 == 0 and time.monotonic() - start > seconds:
            raise TimeoutError
        if chosen.bit_count() == alpha:
            consume(chosen)
            return
        if chosen.bit_count() + len(clique_cover(adj, mask)) < alpha:
            return
        v = max(bits(mask), key=lambda x: (adj[x] & mask).bit_count())
        b = 1 << v
        visit(mask & ~b & ~adj[v], chosen | b)
        visit(mask & ~b, chosen)

    try:
        visit((1 << len(adj)) - 1, 0)
    except TimeoutError:
        return {"status": "TIME_LIMIT", "maximum_sets_seen": count,
                "private_score_seen": best_rho, "search_nodes": nodes,
                "elapsed_seconds": time.monotonic() - start,
                "scope": "Incomplete enumeration; no primary-optimality conclusion"}
    return {"status": "EXACT", "maximum_sets": count, "primary_score": best_rho,
            "primary_optimal_sets": best_count, "search_nodes": nodes,
            "minimum_degree": min(degrees), "maximum_degree": max(degrees),
            "best_possible_positive_degree": exists_degree,
            "worst_primary_set_minimum_positive_degree": worst_set_degree,
            "best_degree_witness": exists_witness, "worst_degree_witness": worst_witness,
            "primary_positive_vertex_union": list(bits(positive_union)),
            "maximum_set_stream_sha256": digest.hexdigest(),
            "local_degree_counterexamples": eligible_high_roots,
            "examples": lower_examples, "elapsed_seconds": time.monotonic() - start}


def trim(prime, seed, probe_seconds, total_seconds):
    points, original = polarity(prime)
    started = time.monotonic()
    initial = solve_exact(original, seconds=probe_seconds)
    assert initial["status"] == "EXACT", "initial alpha must be certified before trimming"
    verified_nodes = verify_upper_certificate(original, initial)
    alpha, witness = initial["alpha"], initial["independent_witness"]
    adj = original.copy()
    current_certificate = initial
    order = edges(adj)
    random.Random(seed).shuffle(order)
    steps, retained, pending = [], {}, []
    total_search_nodes = initial["search_nodes"]
    for pass_index in range(2):
        candidates = order if pass_index == 0 else pending
        pending = []
        for u, v in candidates:
            if time.monotonic() - started > total_seconds:
                pending.append((u, v))
                continue
            candidate = adj.copy()
            candidate[u] &= ~(1 << v)
            candidate[v] &= ~(1 << u)
            result = solve_exact(candidate, witness, alpha + 1, probe_seconds)
            total_search_nodes += result["search_nodes"]
            row = {"edge": [u, v], "pass": pass_index, "result": result}
            if result["status"] == "EXACT":
                assert result["alpha"] == alpha
                verified_nodes += verify_upper_certificate(candidate, result)
                adj, current_certificate = candidate, result
                witness = result["independent_witness"]
                row["action"] = "DELETE_PRESERVING_ALPHA"
            elif result["status"] == "TARGET_WITNESS":
                D = result["independent_witness"]
                assert D.bit_count() == alpha + 1 and independent(candidate, D)
                assert D & (1 << u) and D & (1 << v)
                retained[(u, v)] = D
                row["action"] = "KEEP_CRITICAL_EDGE"
            else:
                pending.append((u, v))
                row["action"] = "KEEP_UNRESOLVED_TIME_LIMIT"
            steps.append(row)
        if not pending:
            break
    assert c4_free(adj)
    verify_upper_certificate(adj, current_certificate)
    final_edges = edges(adj)
    for edge, D in retained.items():
        u, v = edge
        assert adj[u] & (1 << v)
        assert [(x, y) for x, y in final_edges if D & (1 << x) and D & (1 << y)] == [edge]
    complete = not pending and set(final_edges) == set(retained)
    prof = all_maximum_profile(adj, alpha, seconds=45)
    out = {"prime": prime, "seed": seed, "vertices": len(adj), "alpha": alpha,
           "point_coordinates": points, "original_edges": edges(original),
           "original_certificate": initial, "edge_order": order,
           "steps": steps, "final_edges": final_edges,
           "final_certificate": current_certificate,
           "critical_edge_witnesses": [{"edge": list(edge), "witness": D} for edge, D in sorted(retained.items())],
           "unresolved_edges": pending, "all_edges_critical": complete,
           "private_profile": prof, "exact_certificate_replay_nodes": verified_nodes,
           "total_search_nodes": total_search_nodes,
           "elapsed_seconds": time.monotonic() - started,
           "probe_seconds_limit": probe_seconds, "trim_seconds_limit": total_seconds}
    print(json.dumps({"prime": prime, "alpha": alpha, "original_edges": len(edges(original)),
                      "final_edges": len(final_edges), "all_edges_critical": complete,
                      "profile_status": prof["status"], "primary_score": prof.get("primary_score"),
                      "best_positive_degree": prof.get("best_possible_positive_degree"),
                      "worst_primary_positive_degree": prof.get("worst_primary_set_minimum_positive_degree"),
                      "elapsed_seconds": out["elapsed_seconds"]}, sort_keys=True), flush=True)
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--probe-seconds", type=float, default=8)
    parser.add_argument("--trim-seconds", type=float, default=150)
    args = parser.parse_args()
    start = time.monotonic()
    source = Path(__file__).resolve()
    digest_before = hashlib.sha256(source.read_bytes()).hexdigest()
    began = dt.datetime.now(dt.timezone.utc).isoformat()
    result = {"status": "RUNNING", "scope": "Bounded exact graph investigation, no asymptotic theorem",
              "python_version": sys.version, "command_argv": [sys.executable, str(source), *sys.argv[1:]],
              "cwd": str(Path.cwd()), "started_at_utc": began, "source_sha256": digest_before,
              "trims": [], "lean_execution": False, "root_theorem_complete": False}
    for q, seed in ((3, 159459), (5, 159460), (7, 159461)):
        result["trims"].append(trim(q, seed, args.probe_seconds, args.trim_seconds))
        args.out.write_text(json.dumps(result, separators=(",", ":"), sort_keys=True) + "\n")
    assert hashlib.sha256(source.read_bytes()).hexdigest() == digest_before
    result.update(status="PASS", source_unchanged=True, elapsed_seconds=time.monotonic() - start,
                  finished_at_utc=dt.datetime.now(dt.timezone.utc).isoformat())
    args.out.write_text(json.dumps(result, separators=(",", ":"), sort_keys=True) + "\n")
    print(json.dumps({"status": "PASS", "all_trims_completed": all(x["all_edges_critical"] for x in result["trims"]),
                      "all_profiles_completed": all(x["private_profile"]["status"] == "EXACT" for x in result["trims"]),
                      "elapsed_seconds": result["elapsed_seconds"]}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
