#!/usr/bin/env python3
"""Exact Boolean negation of the claimed Erdos107 finite packet hypothesis.

Only ordered triples a < b < c matter.  A satisfying assignment extends to the
full Lean function by setting all other arguments to false.  The two pairs of
chains in the conclusion may share interior vertices: the generators below
deliberately do not impose any disjointness requirement.
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations, product
import hashlib
import json
from pathlib import Path

TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1"
UPSTREAM = "19ad41fdc0677e0c307fcd500e6722f52e87c182"
SOURCE_BLOB = "bbf68921225f11cb14b6ef57171b2ef4841fdd2f"


def generate(n: int, compact: bool):
    triples = list(combinations(range(n), 3))
    mapping = {t: i + 1 for i, t in enumerate(triples)}
    variables = [{"kind": "orientation", "indices": list(t)} for t in triples]
    auxiliary = {}
    clauses = []
    provenance = []
    seen = set()
    stats = Counter()

    def v(a, b, c):
        return mapping[a, b, c]

    def aux(kind, a, b):
        key = kind, a, b
        if key not in auxiliary:
            variables.append({"kind": kind, "indices": [a, b]})
            auxiliary[key] = len(variables)
        return auxiliary[key]

    def add(family, indices, literals):
        litset = set(literals)
        if any(-x in litset for x in litset):
            stats[family + ":tautology"] += 1
            return
        clause = tuple(sorted(litset, key=lambda x: (abs(x), x)))
        if clause in seen:
            stats[family + ":duplicate"] += 1
            return
        seen.add(clause)
        clauses.append(clause)
        provenance.append({"family": family, "indices": list(indices)})
        stats[family] += 1

    # Direct truth-table encoding of the exact three-disjunct packet condition.
    # Each forbidden assignment contributes its complementary four-literal clause.
    for a, b, c, d in combinations(range(n), 4):
        vs = [v(a, b, c), v(a, b, d), v(a, c, d), v(b, c, d)]
        for bits in product([False, True], repeat=4):
            x, y, z, w = bits
            allowed = ((x == y and y == z) or (x == y and z == w)
                       or (y == z and z == w))
            if not allowed:
                code = sum(int(t) << i for i, t in enumerate(bits))
                add("packet", (a, b, c, d, code),
                    [-var if bit else var for var, bit in zip(vs, bits)])

    for a, b, c, d, e in combinations(range(n), 5):
        add("no_true_cup5", (a, b, c, d, e),
            [-v(a, b, c), -v(b, c, d), -v(c, d, e)])
    for a, b, c, d, e, f in combinations(range(n), 6):
        add("no_false_cap6", (a, b, c, d, e, f),
            [v(a, b, c), v(b, c, d), v(c, d, e), v(d, e, f)])

    for a, b in combinations(range(n), 2):
        inside = range(a + 1, b)
        if compact:
            # Existential extension: each auxiliary means the named chain exists.
            # Forward implications plus exclusion clauses are equisatisfiable
            # with the direct pair clauses.  No converse is needed for UNSAT.
            p4, n4 = aux("true_cup4", a, b), aux("false_cap4", a, b)
            p3, n5 = aux("true_cup3", a, b), aux("false_cap5", a, b)
            add("exclude_joined44", (a, b), [-p4, -n4])
            add("exclude_joined35", (a, b), [-p3, -n5])
            for x, y in combinations(inside, 2):
                add("true_cup4_implies", (a, b, x, y),
                    [-v(a, x, y), -v(x, y, b), p4])
                add("false_cap4_implies", (a, b, x, y),
                    [v(a, x, y), v(x, y, b), n4])
            for x in inside:
                add("true_cup3_implies", (a, b, x), [-v(a, x, b), p3])
            for u, vv, w in combinations(inside, 3):
                add("false_cap5_implies", (a, b, u, vv, w),
                    [v(a, u, vv), v(u, vv, w), v(vv, w, b), n5])
        else:
            for (x, y), (u, vv) in product(combinations(inside, 2), repeat=2):
                add("no_joined44", (a, b, x, y, u, vv),
                    [-v(a, x, y), -v(x, y, b), v(a, u, vv), v(u, vv, b)])
            for x in inside:
                for u, vv, w in combinations(inside, 3):
                    add("no_joined35", (a, b, x, u, vv, w),
                        [-v(a, x, b), v(a, u, vv), v(u, vv, w), v(vv, w, b)])

    for a, b, c, bit in [(6, 7, 8, False), (7, 8, 9, False),
                         (5, 6, 7, True), (8, 9, 10, True)]:
        add("fixed", (a, b, c, int(bit)), [v(a, b, c) if bit else -v(a, b, c)])
    return variables, clauses, provenance, stats


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--output", type=Path, default=Path(__file__).parent)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    variables, clauses, provenance, stats = generate(16, args.compact)
    label = "compact" if args.compact else "direct"
    cnf = (f"p cnf {len(variables)} {len(clauses)}\n"
           + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
    (args.output / f"{label}.cnf").write_text(cnf)
    (args.output / f"{label}-mapping.json").write_text(json.dumps({
        "variables": variables, "clauses": provenance}, separators=(",", ":")) + "\n")
    report = {"target": TARGET, "upstream": UPSTREAM, "source_blob": SOURCE_BLOB,
              "encoding": label, "variable_count": len(variables),
              "clause_count": len(clauses), "clause_families": dict(stats),
              "cnf_sha256": hashlib.sha256(cnf.encode()).hexdigest(),
              "preserves_interior_overlap": True,
              "solver_result": "NOT_RUN"}
    (args.output / f"{label}-encoding.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
