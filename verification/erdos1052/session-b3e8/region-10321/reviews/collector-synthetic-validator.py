#!/usr/bin/env python3
"""Synthetic negative checks only; never fabricate an actual Lean graph receipt."""

import copy
import hashlib
import importlib.util
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("full_graph_validator", HERE / "validate_full_graph.py")
validator = importlib.util.module_from_spec(spec)
spec.loader.exec_module(validator)

LEAF = "H3Region10321B3e8"
GUARD = "Region10321ContractB3e8"
TABLE = "WitegNumericInstructions.sixHolesCells"
POSITION = "E1052SessionB3e8.Row841Compact.position"
MIDDLE = "UnfilteredForeignNamespace.bridge"


def fixture():
    # These graphs exist only in memory as deliberately synthetic test data.
    # Their labels exercise parser checks, not historical or actual proof claims.
    nodes = {}
    for name in sorted(validator.RETAINED_ROOTS | {TABLE, POSITION, MIDDLE}):
        module = GUARD if name.endswith("exact_registered_contract") else LEAF
        if name == MIDDLE:
            module = "SomeImportedDependency"
        nodes[name] = {
            "name": name, "name_components": [{"str": s} for s in name.split(".")],
            "defining_module": module, "kind": "theorem", "unsafe": False,
            "has_value": True, "type_dependencies": [], "value_dependencies": [],
            "kernel_structural_dependencies": [], "source_mutual_group_dependencies": [],
            "source_range": None,
        }
    nodes[POSITION]["value_dependencies"] = [MIDDLE]
    nodes[MIDDLE]["value_dependencies"] = [TABLE]
    sources = {name for name, n in nodes.items() if n["defining_module"] in {LEAF, GUARD}}
    seeds = sources | validator.RETAINED_ROOTS
    return {
        "schema": validator.SCHEMA,
        "collector_status": "ACTUALLY_READ_CHECKED_ENVIRONMENT",
        "trust_level": 0, **validator.FLAGS,
        "source_modules": [LEAF, GUARD], "source_declarations": sorted(sources),
        "publication_roots": sorted(validator.PUBLICATION_ROOTS),
        "retained_roots": sorted(validator.RETAINED_ROOTS),
        "collection_seeds": sorted(seeds), "missing_constants": [],
        "publication_reachable": sorted(validator.reachable(nodes, validator.PUBLICATION_ROOTS)),
        "retained_reachable": sorted(validator.reachable(nodes, validator.RETAINED_ROOTS)),
        "collected_constants": sorted(nodes), "constant_count": len(nodes),
        "nodes": list(nodes.values()),
    }


def fail(label, transform, checks):
    graph = fixture()
    transform(graph)
    try:
        validator.validate(graph)
    except ValueError as exc:
        checks.append({"case": label, "expected": "REJECT", "result": "REJECT", "reason": str(exc)})
    else:
        raise RuntimeError("validator accepted invalid synthetic fixture: " + label)


def main():
    checks = []
    graph = fixture()
    validator.validate(graph)
    blocked = validator.assess_removal(graph, [TABLE])
    assert blocked["compiled_constant_graph_allows_proposal"] is False
    assert blocked["publication_root_conflicts"] == []
    assert blocked["retained_source_conflicts"] == [TABLE]
    assert blocked["pruning_accepted"] is False
    checks.append({"case": "unused retained source crosses foreign namespace to table",
                   "expected": "BLOCK_REMOVAL", "result": "BLOCK_REMOVAL"})
    allowed = validator.assess_removal(graph, [TABLE, POSITION])
    assert allowed["compiled_constant_graph_allows_proposal"] is True
    assert allowed["pruning_accepted"] is False
    checks.append({"case": "unreachable source group removed together",
                   "expected": "GRAPH_ONLY_NO_PROOF_VERDICT", "result": "GRAPH_ONLY_NO_PROOF_VERDICT"})
    fail("old relevant graph schema", lambda g: g.update(schema="old-relevant-graph"), checks)
    fail("namespace-filter flag", lambda g: g.update(namespace_filter_applied=True), checks)
    fail("relevant-only edge field", lambda g: g.update(relevant_direct_edges=[]), checks)
    fail("incomplete export", lambda g: g.update(complete=False), checks)
    fail("missing declaration", lambda g: g.update(missing_constants=[MIDDLE]), checks)
    fail("unknown exported edge target",
         lambda g: g["nodes"][0]["value_dependencies"].append("Omitted.foreign.constant"), checks)
    fail("missing mandatory guard root",
         lambda g: g["publication_roots"].remove("E1052SessionB3e8.Region10321Guard.exact_registered_contract"), checks)
    fail("missing required certificate root",
         lambda g: g["retained_roots"].remove("WitegNumericInstructions.single"), checks)
    fail("silently omitted source declaration",
         lambda g: g["source_declarations"].remove(POSITION), checks)
    fail("duplicate display name", lambda g: g["nodes"].append(copy.deepcopy(g["nodes"][0])), checks)
    fail("opaque/theorem body metadata unavailable",
         lambda g: g["nodes"][0].update(has_value=False), checks)
    fail("recursor-body traversal disabled", lambda g: g.update(recursor_rule_rhs_included=False), checks)
    fail("guard trust not zero", lambda g: g.update(trust_level=1), checks)
    fail("forged publication closure", lambda g: g["publication_reachable"].append(TABLE), checks)
    fail("missing kernel structural edge field",
         lambda g: g["nodes"][0].pop("kernel_structural_dependencies"), checks)
    fail("missing mutual-group field", lambda g: g["nodes"][0].pop("source_mutual_group_dependencies"), checks)
    source = (HERE / "validate_full_graph.py").read_bytes()
    report = {
        "schema": "e1052-full-graph-validator-synthetic-negative-checks-v1",
        "session_id": "sess-20261214-0606-b3e8",
        "status": "SYNTHETIC_VALIDATOR_CHECKS_ONLY",
        "validator_sha256": hashlib.sha256(source).hexdigest(),
        "checks": checks, "checks_passed": len(checks),
        "actual_Lean_graph_read": False, "new_Lean_execution": False,
        "source_pruned": False, "pruning_accepted": False, "full_H3_proof": False,
    }
    (HERE / "validator-negative-checks.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"checks_passed": len(checks), "actual_Lean_graph_read": False, "pruning_accepted": False}))


if __name__ == "__main__":
    main()
