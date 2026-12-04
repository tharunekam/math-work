#!/usr/bin/env python3
"""Check the strengthened exact-two-support budget and a focused skeleton family."""

import argparse
import datetime as dt
import hashlib
import itertools
import json
import random
import sys
import time
from collections import defaultdict
from pathlib import Path

import lex_private_check as lex


base = lex.base


class Check:
    def __init__(self):
        self.counts = defaultdict(int)
        self.counterexamples = {}

    def graph(self, adj, label):
        assert base.c4_free(adj)
        alpha, winners = base.maximum_independent_sets(adj)
        profiles = {I: lex.profile(adj, I) for I in winners}
        best_score = max(p["score"] for p in profiles.values())
        self.counts["graphs"] += 1
        self.counts["maximum_independent_sets"] += len(winners)
        for I, p in profiles.items():
            if p["score"][0] != best_score[0]:
                continue
            self.counts["primary_optimal_sets"] += 1
            roots = list(base.bits(p["positive"]))
            all_positive = [q for q, support in p["supports"].items()
                            if support.bit_count() >= 2 and not (support & p["zero"])]
            positive_two = [q for q in all_positive if p["supports"][q].bit_count() == 2]
            mixed = [q for q, support in p["supports"].items()
                     if support.bit_count() == 2 and support & p["positive"] and support & p["zero"]]
            for selected in itertools.product(*(list(base.bits(p["private"][v])) for v in roots)):
                reps = dict(zip(roots, selected))
                H = {tuple(sorted((u, v))) for u, v in itertools.combinations(roots, 2)
                     if adj[reps[u]] & (1 << reps[v])}
                edge_count = len(H)
                near, far_positive, far_mixed = [], [], []
                charges = {}
                for q in positive_two + mixed:
                    near_roots = [v for v in roots if p["supports"][q] & (1 << v)
                                  and adj[q] & (1 << reps[v])]
                    if near_roots:
                        v = near_roots[0]
                        assert p["private"][v].bit_count() == 1
                        assert v not in charges
                        charges[v] = q
                        near.append(q)
                    elif q in positive_two:
                        far_positive.append(q)
                    else:
                        far_mixed.append(q)
                far_edges = {tuple(base.bits(p["supports"][q])) for q in far_positive}
                assert len(far_edges) == len(far_positive)
                assert far_edges <= H

                oriented_losses, gains = set(), 0
                for v, x in reps.items():
                    _, gained, lost, _, _ = lex.swap_data(adj, p, v, x)
                    assert len(gained) <= len(lost)
                    gains += len(gained)
                    for u in lost:
                        edge = tuple(sorted((v, u)))
                        assert edge in H
                        assert edge not in far_edges, "the far two-support vertex replaces this fiber"
                        oriented_losses.add((v, u))
                assert gains == len(far_mixed)
                assert len(far_mixed) <= len(oriented_losses)
                assert len(oriented_losses) <= 2 * (edge_count - len(far_positive))
                assert len(far_mixed) + 2 * len(far_positive) <= 2 * edge_count
                assert len(positive_two) + len(mixed) + len(far_positive) <= len(near) + 2 * edge_count
                assert len(near) <= p["singles"].bit_count()
                self.counts["representative_selections"] += 1
                self.counts["far_positive_two_support_vertices"] += len(far_positive)
                self.counts["far_mixed_two_support_vertices"] += len(far_mixed)
                self.counts["excluded_loss_orientations"] += 2 * len(far_positive)

                combined = len(all_positive) + len(mixed)
                if combined > p["singles"].bit_count() + 2 * edge_count:
                    name = "full_bound_under_primary_optimality"
                    record = lex.graph_record(adj, label, p, global_best_score=list(best_score),
                                              representatives=reps, singleton_roots=p["singles"].bit_count(),
                                              representative_edges=edge_count, all_positive=all_positive,
                                              mixed=mixed, combined=combined,
                                              secondary_optimal=p["score"] == best_score)
                    self.counterexamples.setdefault(name, record)
                    if p["score"] == best_score:
                        self.counterexamples.setdefault("full_bound_under_lex_optimality", record)
        return alpha, profiles, best_score


def skeleton_family(check):
    edges = [(0, 8), (1, 9), (2, 10), (8, 9),
             (11, 0), (11, 1), (11, 2), (12, 0), (12, 3), (13, 1), (13, 4),
             (14, 0), (14, 5), (14, 8), (15, 1), (15, 6), (15, 9),
             (16, 2), (16, 7), (16, 10)]
    I = (1 << 8) - 1
    candidates = [(u, v) for u, v in itertools.combinations(range(11, 17), 2)
                  if base.c4_free(base.graph(17, edges + [(u, v)]))]
    accepted, distribution, least, least_witness = 0, defaultdict(int), (99, 99), None
    for mask in range(1 << len(candidates)):
        added = [edge for index, edge in enumerate(candidates) if mask & (1 << index)]
        adj = base.graph(17, edges + added)
        if not base.c4_free(adj):
            continue
        accepted += 1
        alpha, profiles, best = check.graph(adj, f"skeleton_completion_{mask}")
        assert alpha == 8 and I in profiles
        assert profiles[I]["score"] == (3, 3)
        assert best >= (4, 4), "the intended skeleton set is never private-optimal"
        distribution[str(best)] += 1
        if best < least:
            least = best
            best_I = next(K for K, p in profiles.items() if p["score"] == best)
            least_witness = {"added_edges": added, "best_I": list(base.bits(best_I)),
                             "best_private_score": list(best), "maximum_sets": len(profiles)}
    assert len(candidates) == 9 and accepted == 73
    return {"base_edges": edges, "I": list(range(8)), "allowed_single_edges": candidates,
            "all_subsets_considered": 1 << len(candidates), "c4_free_completions": accepted,
            "maximum_private_score_distribution": dict(distribution),
            "least_optimal_score": list(least), "least_score_witness": least_witness,
            "intended_I_score": [3, 3], "intended_I_full_bound_lhs": 6,
            "intended_I_full_bound_rhs": 5,
            "conclusion": "The intended I violates the stronger count but never its required optimality hypothesis."}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--samples", type=int, default=400)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    sources = [Path(__file__).resolve(), Path(lex.__file__).resolve(), Path(base.__file__).resolve()]
    before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    monotonic = time.monotonic()
    check = Check()

    def visit(adj):
        if adj:
            check.graph(adj, f"exhaustive_n{len(adj)}")
        if len(adj) < args.max_n:
            for child in base.extensions(adj):
                visit(child)

    visit(())
    rng = random.Random(159041)
    for index in range(args.samples):
        n = rng.randint(8, 16)
        density = (0.3, 0.5, 0.75, 1.0)[index % 4]
        check.graph(lex.sampled_graph(n, rng, density), f"existing_sample_{index}_n{n}")
    skeleton = skeleton_family(check)
    after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    assert before == after
    result = {"status": "PASS", "scope": "Exact finite supporting checks; no root theorem completion",
              "command_argv": [sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]],
              "cwd": str(Path.cwd()), "python_version": sys.version,
              "started_at_utc": started, "completed_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
              "elapsed_seconds": time.monotonic() - monotonic,
              "source_sha256_before": before, "source_sha256_after": after, "source_unchanged": True,
              "parameters": vars(args) | {"out": str(args.out)},
              "counts": dict(check.counts), "full_bound_counterexamples": check.counterexamples,
              "skeleton_family": skeleton, "lean_execution": False,
              "official_checker_execution": False, "root_theorem_complete": False}
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "counts": result["counts"],
                      "counterexamples": list(check.counterexamples),
                      "skeleton_completions": skeleton["c4_free_completions"],
                      "elapsed_seconds": result["elapsed_seconds"]}, sort_keys=True))


if __name__ == "__main__":
    main()
