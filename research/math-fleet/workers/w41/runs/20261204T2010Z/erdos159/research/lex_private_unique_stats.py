#!/usr/bin/env python3
"""Cheap unique-maximum statistic on exactly the already checked graph families."""

import datetime as dt
import hashlib
import json
import random
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

import lex_private_check as lex


base = lex.base
directory = Path(__file__).resolve().parent
sources = [Path(__file__).resolve(), Path(lex.__file__).resolve(), Path(base.__file__).resolve()]
before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
started = dt.datetime.now(dt.timezone.utc).isoformat()
monotonic = time.monotonic()
counts = defaultdict(lambda: {"graphs": 0, "unique_maximum_graphs": 0})
best = {}


def check(adj, family, label):
    a, winners = base.maximum_independent_sets(adj)
    counts[family]["graphs"] += 1
    if len(winners) != 1:
        return
    counts[family]["unique_maximum_graphs"] += 1
    I = winners[0]
    for q in base.bits(((1 << len(adj)) - 1) ^ I):
        assert (adj[q] & I).bit_count() >= 2, "a private swap would contradict uniqueness"
    ratio = Fraction(len(adj), a)
    if family not in best or ratio > Fraction(best[family]["ratio_numerator"], best[family]["ratio_denominator"]):
        best[family] = {"label": label, "n": len(adj), "alpha": a,
                        "ratio_numerator": ratio.numerator, "ratio_denominator": ratio.denominator,
                        "I": list(base.bits(I)), "edges": base.edges(adj),
                        "triangle_free": base.triangle_free(adj)}


def visit(adj):
    n = len(adj)
    if n:
        check(adj, f"exhaustive_n{n}", f"exhaustive_n{n}")
    if n < 7:
        for child in base.extensions(adj):
            visit(child)


visit(())
specified = [
    (base.graph(8, [(i, i + 1) for i in range(7)]), "path_P8"),
    (base.graph(5, [(0, 2), (0, 4), (1, 3), (1, 4), (2, 4)]), "triangle_with_length_two_attachment"),
    (base.graph(11, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
                     (1, 5), (5, 6), (2, 7), (7, 8), (3, 9), (9, 10)]),
     "C5_with_three_length_two_attachments"),
]
for adj, label in specified:
    check(adj, "specified", label)
rng = random.Random(159041)
for index in range(400):
    n = rng.randint(8, 16)
    density = (0.3, 0.5, 0.75, 1.0)[index % 4]
    check(lex.sampled_graph(n, rng, density), "existing_samples", f"sample_{index}_n{n}")
after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
assert before == after
result = {"status": "PASS", "scope": "Statistic only, on the previously checked finite families",
          "command_argv": [sys.executable, str(Path(__file__).resolve())],
          "cwd": str(Path.cwd()), "python_version": sys.version,
          "started_at_utc": started, "completed_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
          "elapsed_seconds": time.monotonic() - monotonic,
          "source_sha256_before": before, "source_sha256_after": after, "source_unchanged": True,
          "counts": dict(counts), "largest_ratio_witness_by_family": best,
          "lean_execution": False, "official_checker_execution": False, "root_theorem_complete": False}
path = directory / "lex_private_unique_stats.json"
path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status": result["status"], "counts": result["counts"],
                  "largest_ratios": {k: [v["n"], v["alpha"]] for k, v in best.items()},
                  "elapsed_seconds": result["elapsed_seconds"], "result": str(path)}, sort_keys=True))
