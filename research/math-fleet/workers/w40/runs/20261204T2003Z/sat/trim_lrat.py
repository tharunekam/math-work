#!/usr/bin/env python3
"""Independently check a positive-hint LRAT/RUP proof and trim its dependency DAG.

Deletion commands are ignored: retaining previously proved clauses is sound.
Every retained learned clause is verified by explicit Boolean unit propagation
under the negation of that clause.  No trust in the SAT solver is used here.
This executable receipt is not a replacement for Lean's kernel verification.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_cnf(path):
    clauses = {}
    pending = []
    variables = expected = None
    for line in path.read_text().splitlines():
        if not line or line.startswith("c"):
            continue
        if line.startswith("p"):
            _, kind, nv, nc = line.split()
            assert kind == "cnf"
            variables, expected = int(nv), int(nc)
            continue
        for token in line.split():
            lit = int(token)
            if lit:
                pending.append(lit)
            else:
                clauses[len(clauses) + 1] = tuple(pending)
                pending = []
    assert not pending and len(clauses) == expected
    assert max(abs(l) for c in clauses.values() for l in c) <= variables
    return variables, clauses


def check_rup(clause, hints, clauses):
    assignment = {}
    for lit in clause:
        var, value = abs(lit), lit < 0
        if var in assignment and assignment[var] != value:
            return []  # A tautology is already valid.
        assignment[var] = value
    used = []
    for hint in hints:
        assert hint > 0, "RAT/negative LRAT hints are deliberately unsupported"
        reason = clauses[hint]
        remaining = []
        satisfied = False
        for lit in reason:
            val = assignment.get(abs(lit))
            if val is None:
                remaining.append(lit)
            elif val == (lit > 0):
                satisfied = True
                break
        assert not satisfied, ("satisfied hint", hint)
        assert len(remaining) <= 1, ("nonunit hint", hint, remaining)
        used.append(hint)
        if not remaining:
            return used
        lit = remaining[0]
        assignment[abs(lit)] = lit > 0
    raise AssertionError("RUP hint chain did not reach a contradiction")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("label")
    args = parser.parse_args()
    root = Path(__file__).parent
    cnf_path = root / f"{args.label}.cnf"
    proof_path = root / f"{args.label}.lrat"
    nvars, clauses = read_cnf(cnf_path)
    original_count = len(clauses)
    original = dict(clauses)
    additions = {}
    final = None
    start = time.monotonic()
    deletion_lines = 0
    for line_number, line in enumerate(proof_path.open(), 1):
        tokens = line.split()
        if not tokens:
            continue
        if len(tokens) > 1 and tokens[1] == "d":
            deletion_lines += 1
            continue
        ints = list(map(int, tokens))
        cid = ints[0]
        split = ints.index(0, 1)
        clause = tuple(ints[1:split])
        assert ints[-1] == 0 and 0 not in ints[split + 1:-1]
        hints = ints[split + 1:-1]
        assert cid not in clauses, ("duplicate clause id", cid)
        try:
            used = check_rup(clause, hints, clauses)
        except Exception as error:
            raise AssertionError((line_number, cid, str(error))) from error
        clauses[cid] = clause
        additions[cid] = used
        if not clause:
            final = cid
    assert final is not None, "No final empty clause"

    needed = set()
    stack = [final]
    while stack:
        cid = stack.pop()
        if cid in needed:
            continue
        needed.add(cid)
        if cid > original_count:
            stack.extend(additions[cid])
    base = sorted(cid for cid in needed if cid <= original_count)
    derived = sorted(cid for cid in needed if cid > original_count)
    renumber = {old: i + 1 for i, old in enumerate(base + derived)}
    core_cnf = (f"p cnf {nvars} {len(base)}\n" +
                "".join(" ".join(map(str, clauses[cid])) + " 0\n" for cid in base))
    core_proof = "".join(
        str(renumber[cid]) + " " + " ".join(map(str, clauses[cid])) + " 0 " +
        " ".join(str(renumber[hint]) for hint in additions[cid]) + " 0\n"
        for cid in derived)
    (root / f"{args.label}-core.cnf").write_text(core_cnf)
    (root / f"{args.label}-core.lrat").write_text(core_proof)
    mapping = json.loads((root / f"{args.label}-mapping.json").read_text())
    if "reference" in mapping:
        base_mapping = json.loads((root / mapping["reference"]).read_text())
        mapping = {"variables": base_mapping["variables"],
                   "clauses": base_mapping["clauses"] + mapping["extra_clauses"]}
    records = [{**mapping["clauses"][cid - 1],
                "id": renumber[cid], "original_id": cid,
                "source_original_id": mapping["clauses"][cid - 1].get(
                    "source_original_id", mapping["clauses"][cid - 1].get("original_id", cid)),
                "literals": list(original[cid])} for cid in base]
    (root / f"{args.label}-core-mapping.json").write_text(json.dumps({
        "variables": mapping["variables"], "clauses": records},
        separators=(",", ":")) + "\n")
    report = {
        "label": args.label, "independent_rup_check": "PASS",
        "original_clauses": original_count, "checked_additions": len(additions),
        "ignored_deletion_lines": deletion_lines, "final_empty_id": final,
        "core_original_clauses": len(base), "core_derived_clauses": len(derived),
        "core_families": dict(Counter(r["family"] for r in records)),
        "core_cnf_bytes": len(core_cnf), "core_lrat_bytes": len(core_proof),
        "input_cnf_sha256": digest(cnf_path), "input_lrat_sha256": digest(proof_path),
        "core_cnf_sha256": digest(root / f"{args.label}-core.cnf"),
        "core_lrat_sha256": digest(root / f"{args.label}-core.lrat"),
        "elapsed_seconds": time.monotonic() - start,
        "formal_lean_verification": "PENDING",
    }
    (root / f"{args.label}-certificate.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2), flush=True)


if __name__ == "__main__":
    main()
