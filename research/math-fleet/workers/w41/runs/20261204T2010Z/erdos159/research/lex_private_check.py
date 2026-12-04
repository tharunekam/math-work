#!/usr/bin/env python3
"""Exact checks of private-fiber optimality and its one-swap consequences.

The primary objective is the number of nonempty private fibers among maximum
independent sets. The secondary objective is their total cardinality. The new
claims are finite exchange identities/restrictions, not an asymptotic theorem.
Only the standard library and the unchanged sibling enumeration module are used.
"""

import argparse
import datetime as dt
import hashlib
import itertools
import json
import platform
import random
import sys
import time
from collections import defaultdict
from pathlib import Path

import skeptic_exhaustive as base


def profile(adj, I):
    outside = ((1 << len(adj)) - 1) ^ I
    private = {v: 0 for v in base.bits(I)}
    supports, pairs = {}, {}
    for q in base.bits(outside):
        support = adj[q] & I
        assert support, "a maximum independent set must dominate"
        supports[q] = support
        if support.bit_count() == 1:
            private[next(base.bits(support))] |= 1 << q
        elif support.bit_count() == 2:
            assert support not in pairs, "C4 pair uniqueness"
            pairs[support] = q
    for v, fiber in private.items():
        assert fiber.bit_count() <= 2
        assert all((adj[x] & fiber) == (fiber ^ (1 << x)) for x in base.bits(fiber))
    positive = sum(1 << v for v, fiber in private.items() if fiber)
    singles = sum(1 << v for v, fiber in private.items() if fiber.bit_count() == 1)
    return {"I": I, "outside": outside, "private": private, "supports": supports,
            "pairs": pairs, "positive": positive, "zero": I ^ positive,
            "singles": singles,
            "score": (positive.bit_count(), sum(x.bit_count() for x in private.values()))}


def swap_data(adj, p, v, x):
    gains, losses, added, deleted = [], [], 0, 0
    predicted = {}
    for u, fiber in p["private"].items():
        if u == v:
            continue
        q = p["pairs"].get((1 << u) | (1 << v))
        gain = q is not None and not (adj[x] & (1 << q))
        lost = fiber & adj[x]
        assert lost.bit_count() <= 1
        predicted[u] = (fiber & ~adj[x]) | ((1 << q) if gain else 0)
        added += int(gain)
        deleted += lost.bit_count()
        if not fiber and gain:
            gains.append(u)
        if fiber.bit_count() == 1 and lost and not gain:
            losses.append(u)
    predicted[x] = (1 << v) | (p["private"][v] ^ (1 << x))
    return predicted, gains, losses, added, deleted


def graph_record(adj, label, p, **extra):
    return {"label": label, "n": len(adj), "edges": base.edges(adj),
            "I": list(base.bits(p["I"])), "alpha": p["I"].bit_count(),
            "private_score": list(p["score"]),
            "private_fibers": {str(v): list(base.bits(f)) for v, f in p["private"].items()},
            **extra}


class Check:
    def __init__(self):
        self.counts = defaultdict(int)
        self.exhaustive_by_n = defaultdict(lambda: defaultdict(int))
        self.counterexamples = {}
        self.examples = {}

    def remember_false(self, name, adj, label, p, **extra):
        if name not in self.counterexamples:
            self.counterexamples[name] = graph_record(adj, label, p, **extra)

    def check_graph(self, adj, label, exhaustive=False):
        assert base.c4_free(adj)
        alpha, winners = base.maximum_independent_sets(adj)
        profiles = {I: profile(adj, I) for I in winners}
        best_score = max(p["score"] for p in profiles.values())
        best_primary = best_score[0]
        self.counts["graphs"] += 1
        self.counts["maximum_independent_sets"] += len(winners)
        if exhaustive:
            self.exhaustive_by_n[len(adj)]["graphs"] += 1
            self.exhaustive_by_n[len(adj)]["maximum_independent_sets"] += len(winners)

        for I, p in profiles.items():
            is_primary = p["score"][0] == best_primary
            is_lex = p["score"] == best_score
            if is_primary:
                self.counts["primary_optimal_sets"] += 1
            if is_lex:
                self.counts["lex_optimal_sets"] += 1
            for v in base.bits(p["positive"]):
                for x in base.bits(p["private"][v]):
                    new_I = (I ^ (1 << v)) | (1 << x)
                    assert new_I in profiles, "the private swap preserves maximum size"
                    new_p = profiles[new_I]
                    predicted, gains, losses, added, deleted = swap_data(adj, p, v, x)
                    assert predicted == new_p["private"]
                    assert new_p["score"][0] - p["score"][0] == len(gains) - len(losses)
                    assert new_p["score"][1] - p["score"][1] == added - deleted
                    self.counts["exact_one_swap_updates"] += 1
                    if is_primary:
                        assert len(gains) <= len(losses)
                        self.counts["primary_gain_loss_checks"] += 1
                    if is_lex and len(gains) == len(losses):
                        assert added <= deleted
                        self.counts["secondary_tie_checks"] += 1
                    if is_primary and not is_lex and len(gains) == len(losses) and added > deleted:
                        self.remember_false("primary_alone_controls_secondary", adj, label, p,
                                            swapped_root=v, representative=x,
                                            new_I=list(base.bits(new_I)),
                                            new_score=list(new_p["score"]),
                                            global_best_score=list(best_score),
                                            primary_optimal=True, lex_optimal=False)

            if not is_lex:
                continue
            positive_roots = list(base.bits(p["positive"]))
            all_positive = [q for q, support in p["supports"].items()
                            if support.bit_count() >= 2 and not (support & p["zero"])]
            mixed = [q for q, support in p["supports"].items()
                     if support.bit_count() == 2 and support & p["zero"]
                     and support & p["positive"]]
            choices = [list(base.bits(p["private"][v])) for v in positive_roots]
            # All choices matter only when mixed traces exist; individual swap
            # identities already checked every representative in every fiber.
            rep_choices = itertools.product(*choices) if mixed else [tuple(c[0] for c in choices)]
            for selected in rep_choices:
                reps = dict(zip(positive_roots, selected))
                R = sum(1 << x for x in selected)
                assert R.bit_count() == len(selected)
                R_single = sum(1 << reps[v] for v in base.bits(p["singles"]))
                edge_count = sum((adj[x] & R).bit_count() for x in selected) // 2
                directed_singleton_edges = sum((adj[x] & R_single).bit_count() for x in selected)
                avoiding_mixed = []
                total_losses = 0
                for v, x in reps.items():
                    _, gains, losses, _, _ = swap_data(adj, p, v, x)
                    current = [q for q in mixed if p["supports"][q] & (1 << v)
                               and not (adj[q] & (1 << x))]
                    assert len(current) == len(gains)
                    avoiding_mixed.extend(current)
                    total_losses += len(losses)
                assert len(avoiding_mixed) == len(set(avoiding_mixed))
                assert len(avoiding_mixed) <= total_losses <= directed_singleton_edges <= 2 * edge_count

                vertex_charges, edge_charges = {}, {}
                for q in all_positive + mixed:
                    near = [v for v in positive_roots if p["supports"][q] & (1 << v)
                            and adj[q] & (1 << reps[v])]
                    if near:
                        v = near[0]
                        assert p["private"][v].bit_count() == 1
                        assert v not in vertex_charges
                        vertex_charges[v] = q
                    elif q in all_positive:
                        roots = list(base.bits(p["supports"][q]))
                        available = [(u, v) for u, v in itertools.combinations(roots, 2)
                                     if adj[reps[u]] & (1 << reps[v])]
                        assert available
                        key = available[0]
                        assert key not in edge_charges
                        edge_charges[key] = q
                    else:
                        assert q in avoiding_mixed
                combined = len(all_positive) + len(mixed)
                singles = p["singles"].bit_count()
                assert combined <= singles + 3 * edge_count
                self.counts["representative_selections_checked"] += 1
                if mixed:
                    self.counts["selections_with_mixed_traces"] += 1
                if len(avoiding_mixed) > edge_count:
                    self.remember_false("mixed_avoid_le_one_edge_budget", adj, label, p,
                                        representatives=reps, mixed=mixed,
                                        avoiding_mixed=avoiding_mixed,
                                        representative_edges=edge_count,
                                        singleton_directed_edges=directed_singleton_edges)
                if combined > singles + 2 * edge_count:
                    self.remember_false("combined_le_singletons_plus_two_edges", adj, label, p,
                                        representatives=reps, all_positive=all_positive, mixed=mixed,
                                        combined=combined, singleton_roots=singles,
                                        representative_edges=edge_count)
                if mixed and "nontrivial_lex_mixed_case" not in self.examples:
                    self.examples["nontrivial_lex_mixed_case"] = graph_record(
                        adj, label, p, representatives=reps, all_positive=all_positive, mixed=mixed,
                        avoiding_mixed=avoiding_mixed, representative_edges=edge_count)

            # A second exact restriction: equal-size exchanges deleting only
            # zero-private roots cannot create more new private roots than the
            # surviving positive roots they destroy.
            fixed_reps = {v: next(base.bits(p["private"][v])) for v in positive_roots}
            for other_I, other in profiles.items():
                T, J = I & ~other_I, other_I & ~I
                if not T or T & p["positive"]:
                    continue
                assert T.bit_count() == J.bit_count()
                assert all(not (adj[q] & I & ~T) for q in base.bits(J))
                leaf_supported = {next(base.bits(adj[v] & J)) for v in base.bits(T)
                                  if (adj[v] & J).bit_count() == 1}
                lost_positive = {v for v in positive_roots if not other["private"][v]}
                touched_reps = {v for v, x in fixed_reps.items() if adj[x] & J}
                assert len(leaf_supported) <= len(lost_positive)
                assert lost_positive <= touched_reps
                self.counts["zero_only_equal_exchanges"] += 1
                if leaf_supported:
                    self.counts["zero_only_exchanges_with_leaf_gain"] += 1
                    if "zero_only_leaf_balance" not in self.examples:
                        self.examples["zero_only_leaf_balance"] = graph_record(
                            adj, label, p, removed=list(base.bits(T)), inserted=list(base.bits(J)),
                            leaf_supported=sorted(leaf_supported), lost_positive=sorted(lost_positive),
                            touched_representatives=sorted(touched_reps))


def exhaustive(check, max_n):
    def visit(adj):
        n = len(adj)
        if n:
            check.check_graph(adj, f"exhaustive_n{n}", exhaustive=True)
        if n < max_n:
            for child in base.extensions(adj):
                visit(child)
    visit(())


def sampled_graph(n, rng, density):
    adj = [0] * n
    candidates = list(itertools.combinations(range(n), 2))
    rng.shuffle(candidates)
    for u, v in candidates:
        if rng.random() > density:
            continue
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        if not base.c4_free(adj):
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u
    return tuple(adj)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--samples", type=int, default=240)
    parser.add_argument("--sample-max-n", type=int, default=14)
    parser.add_argument("--seed", type=int, default=159041)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    script = Path(__file__).resolve()
    dependency = Path(base.__file__).resolve()
    paths = [script, dependency]
    before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    monotonic = time.monotonic()
    check = Check()
    exhaustive(check, args.max_n)

    # P8 is a targeted test for the possible loss of a factor two in the
    # directed singleton-edge capacity. The other example is a candidate
    # local construction that must still pass global private optimality.
    check.check_graph(base.graph(8, [(i, i + 1) for i in range(7)]), "path_P8")
    check.check_graph(base.graph(5, [(0, 2), (0, 4), (1, 3), (1, 4), (2, 4)]),
                      "triangle_with_length_two_attachment")
    unicyclic_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
                      (1, 5), (5, 6), (2, 7), (7, 8), (3, 9), (9, 10)]
    check.check_graph(base.graph(11, unicyclic_edges), "C5_with_three_length_two_attachments")

    rng = random.Random(args.seed)
    sample_records = []
    for index in range(args.samples):
        n = rng.randint(8, args.sample_max_n)
        density = (0.3, 0.5, 0.75, 1.0)[index % 4]
        adj = sampled_graph(n, rng, density)
        check.check_graph(adj, f"sample_{index}_n{n}")
        sample_records.append({"n": n, "edges": base.edges(adj)})

    after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
    assert before == after
    sample_bytes = json.dumps(sample_records, sort_keys=True, separators=(",", ":")).encode()
    result = {
        "status": "PASS", "scope": "Finite exact checks and counterexamples, not a root proof",
        "lex_objective": ["maximum independent-set cardinality",
                          "number of nonempty private fibers", "total private-fiber cardinality"],
        "command_argv": [sys.executable, str(script), *sys.argv[1:]],
        "cwd": str(Path.cwd()), "python_version": sys.version, "platform": platform.platform(),
        "started_at_utc": started, "completed_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "elapsed_seconds": time.monotonic() - monotonic,
        "source_sha256_before": before, "source_sha256_after": after, "source_unchanged": True,
        "parameters": vars(args) | {"out": str(args.out)},
        "counts": dict(check.counts),
        "exhaustive_by_n": {str(n): dict(v) for n, v in check.exhaustive_by_n.items()},
        "first_counterexamples_to_stronger_candidates": check.counterexamples,
        "positive_examples": check.examples,
        "sample_graphs_sha256": hashlib.sha256(sample_bytes).hexdigest(),
        "lean_execution": False, "official_checker_execution": False, "root_theorem_complete": False,
        "completion_exit_status": 0,
    }
    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "counts": result["counts"],
                      "counterexamples": list(check.counterexamples),
                      "elapsed_seconds": result["elapsed_seconds"],
                      "result": str(args.out)}, sort_keys=True))


if __name__ == "__main__":
    main()
