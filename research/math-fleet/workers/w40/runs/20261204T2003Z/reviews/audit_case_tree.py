#!/usr/bin/env python3
"""Independent read-only audit of the finite Erdos107 case certificates.

This does not import the generator, trimmer, or certificate emitter. It checks
the actual Boolean formulas, exact retained premises, complete case coverage,
and every positive-hint RUP inference. It is not a Lean kernel receipt.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import time


ROOT = Path(__file__).resolve().parents[1]
SAT = ROOT / "sat"
STARTED = time.monotonic()


def digest(raw):
    return sha256(raw).hexdigest()


def cnf(raw):
    rows = raw.decode("ascii").splitlines()
    header = rows.pop(0).split()
    assert header[:2] == ["p", "cnf"] and len(header) == 4
    variables, count = map(int, header[2:])
    clauses = []
    for row in rows:
        values = list(map(int, row.split()))
        assert values and values[-1] == 0 and 0 not in values[:-1]
        clause = tuple(values[:-1])
        assert len(set(clause)) == len(clause)
        assert all(0 < abs(x) <= variables and -x not in clause for x in clause)
        clauses.append(clause)
    assert len(clauses) == count
    return variables, clauses


def normal(values):
    assert all(-x not in values for x in values)
    return tuple(sorted(set(values), key=lambda x: (abs(x), x)))


tree_raw = (SAT / "split-tree/TREE.json").read_bytes()
tree = json.loads(tree_raw)
base_raw = (SAT / "compact-ternary.cnf").read_bytes()
mapping_raw = (SAT / "compact-ternary-mapping.json").read_bytes()
mapping = json.loads(mapping_raw)
cases_raw = (SAT / "canonical-cases/cases.json").read_bytes()
cases = json.loads(cases_raw)
nv, base = cnf(base_raw)
assert digest(base_raw) == tree["base_sha256"]
assert tree["base_encoding"] == cases["base"] == "compact-ternary"
assert tree["canonical_case_source_blob"] == cases["source_reduction_blob"] == (
    "0a1eb95c8345bb88db74ed2af57fcae7a948bf49")

triples = list(combinations(range(16), 3))
expected_variables = [{"kind": "orientation", "indices": list(t)} for t in triples]
for a, b in combinations(range(16), 2):
    for kind in ["true_cup4", "false_cap4", "true_cup3", "false_cap5"]:
        expected_variables.append({"kind": kind, "indices": [a, b]})
assert mapping["variables"] == expected_variables
assert nv == len(expected_variables) == 1040
ids = {(v["kind"], tuple(v["indices"])): i
       for i, v in enumerate(expected_variables, 1)}


def orient(*points):
    return ids["orientation", tuple(points)]


def aux(kind, a, b):
    assert 0 <= a < b < 16
    return ids[kind, (a, b)]


def ascending(points):
    assert all(0 <= x < 16 for x in points)
    assert all(a < b for a, b in zip(points, points[1:]))


def premise(record):
    family, p = record["family"], record["indices"]
    if family == "packet_no_aba":
        a, b, c, d, i, j, k, bit = p
        ascending([a, b, c, d])
        assert 0 <= i < j < k < 4 and bit in (0, 1)
        atoms = [orient(a, b, c), orient(a, b, d), orient(a, c, d), orient(b, c, d)]
        return normal([(-1 if val else 1) * atoms[idx]
                       for idx, val in zip([i, j, k], [bit, 1 - bit, bit])])
    if family in ("no_true_cup5", "no_false_cap6"):
        ascending(p)
        assert len(p) == (5 if family == "no_true_cup5" else 6)
        sign = -1 if family == "no_true_cup5" else 1
        return normal([sign * orient(*p[i:i + 3]) for i in range(len(p) - 2)])
    if family == "exclude_joined44":
        a, b = p
        return normal([-aux("true_cup4", a, b), -aux("false_cap4", a, b)])
    if family == "exclude_joined35":
        a, b = p
        return normal([-aux("true_cup3", a, b), -aux("false_cap5", a, b)])
    if family in ("true_cup4_implies", "false_cap4_implies"):
        a, b, x, y = p
        ascending([a, x, y, b])
        positive = family == "true_cup4_implies"
        sign = -1 if positive else 1
        kind = "true_cup4" if positive else "false_cap4"
        return normal([sign * orient(a, x, y), sign * orient(x, y, b), aux(kind, a, b)])
    if family == "true_cup3_implies":
        a, b, x = p
        ascending([a, x, b])
        return normal([-orient(a, x, b), aux("true_cup3", a, b)])
    if family == "false_cap5_implies":
        a, b, u, v, w = p
        ascending([a, u, v, w, b])
        return normal([orient(a, u, v), orient(u, v, w), orient(v, w, b),
                       aux("false_cap5", a, b)])
    assert family == "fixed" and tuple(p) in (
        (6, 7, 8, 0), (7, 8, 9, 0), (5, 6, 7, 1), (8, 9, 10, 1))
    return ((1 if p[3] else -1) * orient(*p[:3]),)


assert len(mapping["clauses"]) == len(base) == 35748
for clause, record in zip(base, mapping["clauses"]):
    assert clause == premise(record)
families = Counter(r["family"] for r in mapping["clauses"])
assert dict(families) == {
    "packet_no_aba": 14560, "no_true_cup5": 4368, "no_false_cap6": 8008,
    "exclude_joined44": 120, "exclude_joined35": 120,
    "true_cup4_implies": 1820, "false_cap4_implies": 1820,
    "true_cup3_implies": 560, "false_cap5_implies": 4368, "fixed": 4}
for bits in product([0, 1], repeat=4):
    x, y, z, w = bits
    canonical = (x == y == z) or (x == y and z == w) or (y == z == w)
    no_aba = all(not (bits[i] == bits[k] != bits[j])
                 for i, j, k in combinations(range(4), 3))
    assert canonical == no_aba

A, B, C = orient(12, 13, 14), orient(10, 11, 12), orient(6, 9, 11)
assert cases["case_variables"] == {"A": A, "B": B, "C": C}
assert cases["units"] == [[A, B], [A, -B], [-A, C], [-A, -C]]
for bits in product([False, True], repeat=3):
    assign = dict(zip([A, B, C], bits))
    assert sum(all(assign[abs(x)] == (x > 0) for x in unit)
               for unit in cases["units"]) == 1

nodes = tree["nodes"]
assert tree["complete"] and len(tree["roots"]) == 4
assert dict(Counter(x["status"] for x in nodes.values())) == tree["counts"]
seen, leaves, split_kinds = set(), [], Counter()


def visit(node_id, parent, case, units):
    assert node_id not in seen
    seen.add(node_id)
    node = nodes[node_id]
    assert node["id"] == node_id and node["parent"] == parent
    assert node["canonical_case"] == case and node["units"] == units
    assert len({abs(x) for x in units}) == len(units)
    original_raw = (f"p cnf {nv} {len(base) + len(units)}\n".encode()
                    + base_raw.split(b"\n", 1)[1]
                    + "".join(f"{x} 0\n" for x in units).encode())
    assert digest(original_raw) == node["cnf_sha256"]
    if node["status"] == "solved":
        assert not node.get("children") and node["solver_exit"] == 20
        leaves.append(node)
        return
    assert node["status"] == "split" and len(node["children"]) == 2
    variable = node["split_variable"]
    assert 1 <= variable <= nv and variable not in {abs(x) for x in units}
    assert node["variable_semantics"] == mapping["variables"][variable - 1]
    split_kinds[node["variable_semantics"]["kind"]] += 1
    for child, sign in zip(node["children"], [1, -1]):
        visit(child, node_id, case, units + [sign * variable])


for case, root in enumerate(tree["roots"], 1):
    visit(root, None, case, cases["units"][case - 1])
assert seen == set(nodes)
for case in range(1, 5):
    assert sum((Fraction(1, 2 ** (len(n["units"]) - 2))
                for n in leaves if n["canonical_case"] == case), Fraction()) == 1


def replay(clauses, proof_raw):
    available = list(clauses)
    count, maximum_clause, maximum_hints = 0, 0, 0
    concluded = False
    for line in proof_raw.decode("ascii").splitlines():
        assert not concluded
        row = list(map(int, line.split()))
        stop = row.index(0, 1)
        cid, clause, hints = row[0], tuple(row[1:stop]), row[stop + 1:-1]
        assert row[-1] == 0 and cid == len(available) + 1
        assert hints and all(1 <= i < cid for i in hints)
        assert len(clause) == len(set(clause))
        assert all(0 < abs(x) <= nv and -x not in clause for x in clause)
        truths = {-x for x in clause}
        contradiction = False
        for hint in hints:
            antecedent = available[hint - 1]
            assert all(x not in truths for x in antecedent)
            unset = [x for x in antecedent if -x not in truths]
            assert len(unset) <= 1
            if not unset:
                contradiction = True
                break
            truths.add(unset[0])
        assert contradiction
        available.append(clause)
        count += 1
        maximum_clause = max(maximum_clause, len(clause))
        maximum_hints = max(maximum_hints, len(hints))
        concluded = not clause
    assert concluded
    return count, maximum_clause, maximum_hints


receipts, totals = [], Counter()
for node in leaves:
    label = node["id"]
    stem = SAT / "split-tree" / label
    raw_cnf = stem.with_name(label + "-core.cnf").read_bytes()
    raw_lrat = stem.with_name(label + "-core.lrat").read_bytes()
    raw_map = stem.with_name(label + "-core-mapping.json").read_bytes()
    metadata = json.loads(raw_map)
    cert = json.loads(stem.with_name(label + "-certificate.json").read_text())
    assert cert == node["certificate"]
    assert digest(raw_cnf) == cert["core_cnf_sha256"]
    assert digest(raw_lrat) == cert["core_lrat_sha256"]
    assert cert["input_cnf_sha256"] == node["cnf_sha256"]
    assert cert["input_lrat_sha256"] == node["proof_sha256"]
    assert len(raw_cnf) == cert["core_cnf_bytes"]
    assert len(raw_lrat) == cert["core_lrat_bytes"]
    variables, clauses = cnf(raw_cnf)
    assert variables == nv and len(clauses) == cert["core_original_clauses"]
    assert metadata["variables"] == mapping["variables"]
    assert len(metadata["clauses"]) == len(clauses)
    original = base + [(x,) for x in node["units"]]
    provenance = mapping["clauses"] + [
        {"family": "case_unit", "indices": [abs(x), int(x > 0)]} for x in node["units"]]
    old_ids = []
    for new_id, (clause, record) in enumerate(zip(clauses, metadata["clauses"]), 1):
        old = record["original_id"]
        assert record["id"] == new_id and record["source_original_id"] == old
        assert 1 <= old <= len(original)
        assert clause == tuple(record["literals"]) == original[old - 1]
        assert {k: record[k] for k in ["family", "indices"]} == provenance[old - 1]
        old_ids.append(old)
    assert old_ids == sorted(set(old_ids))
    assert dict(Counter(r["family"] for r in metadata["clauses"])) == cert["core_families"]
    actions, max_clause, max_hints = replay(clauses, raw_lrat)
    assert actions == cert["core_derived_clauses"]
    totals["original_rows_verified"] += len(clauses)
    totals["derived_inferences_replayed"] += actions
    totals["core_cnf_bytes"] += len(raw_cnf)
    totals["core_lrat_bytes"] += len(raw_lrat)
    receipts.append({"node": label, "canonical_case": node["canonical_case"],
                     "units": node["units"], "cnf_sha256": digest(raw_cnf),
                     "lrat_sha256": digest(raw_lrat), "mapping_sha256": digest(raw_map),
                     "original_rows": len(clauses), "derived_inferences": actions,
                     "max_derived_clause_length": max_clause, "max_hints": max_hints})

report = {
    "status": "INDEPENDENT_EXTERNAL_AUDIT_PASS_NOT_LEAN_VERIFIED",
    "audit_source_sha256": digest(Path(__file__).read_bytes()),
    "tree_sha256": digest(tree_raw), "base_sha256": digest(base_raw),
    "base_mapping_sha256": digest(mapping_raw), "cases_sha256": digest(cases_raw),
    "canonical_case_source_blob": cases["source_reduction_blob"],
    "nodes": len(nodes), "splits": tree["counts"]["split"], "leaves": len(leaves),
    "unvisited_nodes": 0, "unresolved_frontier": 0,
    "max_case_literals": max(len(n["units"]) for n in leaves),
    "split_variable_kinds": dict(split_kinds),
    "leaves_by_canonical_case": dict(Counter(n["canonical_case"] for n in leaves)),
    "base_clause_families": dict(families), "totals": dict(totals),
    "maximum_core_lrat_bytes": max(n["certificate"]["core_lrat_bytes"] for n in leaves),
    "checks": ["exact ordered-triple and endpoint-auxiliary variable table",
               "all base clause rows independently reconstructed from semantic families",
               "all 16 packet truth-table assignments",
               "canonical roots partition all eight A/B/C assignments exactly once",
               "every internal node has both opposite Boolean branches",
               "parent links, inherited units, no cycles, no orphan nodes",
               "exact rational leaf coverage weight is one for each root",
               "every retained clause equals an original semantic premise or case unit",
               "all exact certificate digests and premise metadata",
               "every retained RUP inference replayed by independent signed-literal sets"],
    "elapsed_seconds": time.monotonic() - STARTED, "leaves_detail": receipts,
    "formal_lean_verification": "PENDING"}
output = Path(__file__).with_name("case-tree-audit.json")
output.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k != "leaves_detail"}, indent=2))
