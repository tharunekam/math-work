#!/usr/bin/env python3
"""Read-only integration review and finite replay; starts no SAT solver."""

from collections import Counter
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent
STRATEGY = BASE.parent / "strategy"
sys.path.insert(0, str(STRATEGY))
import general_interface_model as general
import general_interface_search as search
from general_interface_symmetry import GeneralSymmetry
import interface_model
from audit_interface_symmetry import MATRICES, reference_point


def cells(t):
    r, c, a, b = t
    return frozenset({(r + a, c + k) for k in range(3)} | {(r + k, c + b) for k in range(3)})


def replay_resolution(model, row, true=None):
    core = row["original_core"]
    current = {-lit for lit in core}
    assert sorted(current) == sorted(row["original_clause"])
    tile_shapes = {i: cells(t) for i, t in enumerate(model["tiles"], 1)}
    hole_by_id = {v: p for p, v in model.get("holes", model["cross_holes"]).items()}
    eliminated = set()
    if true is not None:
        assert all((lit > 0) == (abs(lit) in true) for lit in core)
    for step in row["resolution_steps"]:
        v, b = step["eliminated_positive_tile_literal"], step["blocker"]
        assert v in tile_shapes and v in current and -v not in current and b not in current
        point = tuple(step["conflict_cell"])
        if b in tile_shapes:
            assert point in tile_shapes[v] & tile_shapes[b]
        else:
            assert hole_by_id[b] == point and point in tile_shapes[v]
        ids = step["base_clause_ids"]
        if len(ids) == 1:
            assert set(model["clauses"][ids[0] - 1]) == {-v, -b}
        else:
            assert len(ids) == 2 and b in hole_by_id
            cv = model["covered"][point]
            assert set(model["clauses"][ids[0] - 1]) == {-v, cv}
            assert set(model["clauses"][ids[1] - 1]) == {-cv, -b}
        assert set(step["derived_binary_clause"]) == {-v, -b}
        if true is not None:
            assert b in true
        current.remove(v)
        current.add(-b)
        assert v not in eliminated
        eliminated.add(v)
    assert current == set(row["lifted_clause"])
    assert eliminated == {-lit for lit in core if lit < 0 and -lit in tile_shapes}
    retained = {lit for lit in core if lit < 0 and -lit not in tile_shapes}
    assert {-lit for lit in retained} <= current
    if true is not None:
        assert all((lit > 0) != (abs(lit) in true) for lit in current)
    return len(eliminated), len(retained)


def main():
    sources = {name: STRATEGY / name for name in (
        "general_interface_symmetry.py", "general_interface_search.py", "blocker_lifting.py",
        "general_interface_model.py", "general_quadrant_oracle.py")}
    source_bytes = {name: p.read_bytes() for name, p in sources.items()}
    metadata_path = STRATEGY / "general-budget-results/input.json"
    run = json.loads(metadata_path.read_text())
    assert sha256(source_bytes["general_interface_search.py"]).hexdigest() == run["source_sha256"]
    model = general.build()
    assert general.cnf_hash(model) == run["unscoped_interface_cnf_sha256"]
    exclusion = [lit for bits in model["quadrant_count_bits"] for lit in (-bits[2], bits[3])]
    assert exclusion == run["excluded_case_clause"]
    model["clauses"].append(exclusion)
    assert general.cnf_hash(model) == run["scoped_base_cnf_sha256"]
    sym = GeneralSymmetry(model)
    assert sym.manifest() == run["symmetry"]
    counts = Counter()

    # Reconstruct all semantic images with the independent centered matrices.
    tile_lookup = {cells(t): v for v, t in enumerate(model["tiles"], 1)}
    pattern_lookup = {(q, frozenset(map(tuple, r["holes"]))): r["flag"]
                      for q, rows in enumerate(model["flags"]) for r in rows}
    quads = tuple(frozenset((r, c) for r, c in product(range(35), repeat=2)
                           if r != 17 and c != 17 and (r > 17) == (q >= 2) and (c > 17) == bool(q % 2))
                  for q in range(4))
    quad_lookup = {points: q for q, points in enumerate(quads)}
    independent_maps = {}
    for g in MATRICES:
        point = lambda p: reference_point(p, g)
        qm = [quad_lookup[frozenset(point(p) for p in quad)] for quad in quads]
        mapping = {v: tile_lookup[frozenset(point(p) for p in cells(t))]
                   for v, t in enumerate(model["tiles"], 1)}
        mapping.update({v: model["holes"][point(p)] for p, v in model["holes"].items()})
        for q, rows in enumerate(model["flags"]):
            for row in rows:
                mapping[row["flag"]] = pattern_lookup[qm[q], frozenset(point(tuple(p)) for p in row["holes"])]
            for k, variable in enumerate(model["quadrant_count_bits"][q]):
                mapping[variable] = model["quadrant_count_bits"][qm[q]][k]
        assert mapping == dict(sym.variable_maps[g])
        assert len(mapping) == 4693 and set(mapping) == set(mapping.values())
        for variable, target in mapping.items():
            assert sym.map_literal(variable, g) == target and sym.map_literal(-variable, g) == -target
            counts["signed_semantic_images"] += 2
        independent_maps[g] = mapping

    # Exhaustive numerical budget coverage, independent of a master solve.
    def canonical(q):
        images = []
        for g in sym.transform_ids:
            moved = [None] * 4
            for source, target in enumerate(sym.quadrant_maps[g]):
                moved[target] = q[source]
            images.append(tuple(moved))
        return min(images)
    budgets = []
    for q in product(range(2, 16), repeat=4):
        cross = 15 - sum(q)
        if not 0 <= cross <= 3:
            continue
        if any(q[a] + q[b] < 5 for a, b in ((0, 1), (0, 2), (1, 3), (2, 3))):
            continue
        budgets.append((q, cross))
    all_orbits = {(canonical(q), cross) for q, cross in budgets}
    normalized = [(q, cross) for q, cross in budgets if q[0] <= 3 and q != (3, 3, 3, 3)]
    remaining_orbits = {(canonical(q), cross) for q, cross in normalized}
    assert len(budgets) == 207 and len(all_orbits) == 40 and len(remaining_orbits) == 39
    assert all_orbits - remaining_orbits == {((3, 3, 3, 3), 3)}
    for q in product(range(17), repeat=4):
        exclusion_value = any(not (k >= 3) or k >= 4 for k in q)
        assert exclusion_value == (q != (3, 3, 3, 3))
        counts["exclusion_truth_assignments"] += 1

    # Pin exactly the seed bytes consumed by this run, then verify translation
    # and the local-three guard before any orbit calculation.
    old = interface_model.build()
    old_map = {v: v for v in range(1, 757)}
    old_map.update({v: model["holes"][p] for p, v in old["cross_holes"].items()})
    old_flag_q = {}
    for q, rows in enumerate(old["flags"]):
        target = {r["catalog_index"]: r["flag"] for r in model["flags"][q]}
        for row in rows:
            old_map[row["flag"]] = target[row["catalog_index"]]
            old_flag_q[row["flag"]] = q
    expected_seeds, seed_data = [], {}
    old_core_rows = {}
    for item in run["prior_seed_files"]:
        path = Path(item["path"])
        with path.open("rb") as stream:
            raw = stream.read(item["bytes"])
        assert len(raw) == item["bytes"] and sha256(raw).hexdigest() == item["sha256"] and raw.endswith(b"\n")
        rows = [json.loads(line) for line in raw.splitlines()]
        seed_data[str(path)] = rows
        for line, row in enumerate(rows, 1):
            if path.name == "parents.jsonl" and row["kind"] not in ("exact-quadrant-core", "initial-exact-core"):
                continue
            if "quadrant" not in row:
                continue
            q = row["quadrant"]
            clause = row.get("lifted_clause", row.get("clause"))
            assert all(old_flag_q[abs(lit)] == q for lit in clause if abs(lit) in old_flag_q)
            if path.name == "parents.jsonl":
                assert row["independent_replay"] == "UNSAT"
                assert clause == [-lit for lit in row["core"]]
                old_core_rows[row["parent_id"]] = row
            if path.name == "ready-clauses.jsonl":
                assert row["primary_status"] == row["independent_replay"] == "UNSAT"
                assert set(row["core"]) <= set(row["original_core"])
                assert clause == [-lit for lit in row["core"]]
                assert row["master_cnf_sha256"] == "b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de"
            translated = [old_map[abs(lit)] * (1 if lit > 0 else -1) for lit in clause]
            guard = [-model["quadrant_count_bits"][q][2], model["quadrant_count_bits"][q][3]]
            expected_seeds.append({"kind": "guarded-c3333-local-lemma", "source": str(path),
                                   "source_line": line, "source_quadrant": q, "clause": guard + translated})
    actual_seeds, actual_manifest = search.read_seed_records(model)
    assert actual_seeds == expected_seeds and actual_manifest == run["prior_seed_files"]
    assert len(expected_seeds) == run["initial_seed_parents"] == 4115
    initial_images = set()
    for row in expected_seeds:
        for image in sym.orbit(row["clause"]):
            key = tuple(image["clause"])
            for g in image["transform_ids"]:
                ref = tuple(sorted({independent_maps[g][abs(lit)] * (1 if lit > 0 else -1) for lit in row["clause"]}))
                assert key == ref
                q = sym.quadrant_maps[g][row["source_quadrant"]]
                assert -model["quadrant_count_bits"][q][2] in key and model["quadrant_count_bits"][q][3] in key
                counts["guarded_seed_images"] += 1
            if not any(-lit in key for lit in key):
                initial_images.add(key)
    assert len(initial_images) == run["initial_added_clauses"] == 27168
    for path, rows in seed_data.items():
        if Path(path).name != "lifted-cores.jsonl":
            continue
        for row in rows:
            original = old_core_rows[row["parent_id"]]
            assert row["quadrant"] == original["quadrant"] and row["original_core"] == original["core"]
            steps, preserved = replay_resolution(old, row)
            counts["seed_resolution_steps"] += steps
            counts["seed_lifting_records"] += 1

    # An exhaustive finite set control of the cardinality-context argument.
    universe = set(range(6))
    sets = [{i for i in universe if mask >> i & 1} for mask in range(64)]
    for actual in sets:
        for alternative in sets:
            context = actual <= alternative and len(alternative) <= len(actual)
            assert context == (actual == alternative)
            counts["exact_set_cardinality_controls"] += 1

    # Inspect a complete-line prefix of this run's new proof records. No solver
    # is instantiated: candidates and replay outcomes are read from receipts.
    parent_path = Path("/tmp/w10-180210011b6a-packing/strategy/general-budget/parents.jsonl")
    raw = parent_path.read_bytes()
    raw = raw[:raw.rfind(b"\n") + 1]
    parents = [json.loads(line) for line in raw.splitlines()]
    candidate_cache, latest_core, latest_lift = {}, {}, {}
    kinds = Counter()
    for ordinal, row in enumerate(parents, 1):
        assert row["parent_id"] == ordinal
        kinds[row["kind"]] += 1
        if row["kind"] == "guarded-c3333-local-lemma":
            assert {key: row[key] for key in expected_seeds[ordinal - 1]} == expected_seeds[ordinal - 1]
            continue
        candidate, q = row["candidate"], row["quadrant"]
        if candidate not in candidate_cache:
            path = parent_path.parent / "candidates" / f"assignment-{candidate:06d}.json.gz"
            with gzip.open(path, "rt") as stream:
                assignment = json.load(stream)
            general.verify(model, assignment)
            candidate_cache[candidate] = {lit for lit in assignment if lit > 0}
        true = candidate_cache[candidate]
        assert all((lit > 0) != (abs(lit) in true) for lit in row["clause"])
        if row["kind"] == "exact-arbitrary-hole-quadrant-core":
            allowed = {v for v, t in enumerate(model["tiles"], 1) if cells(t) & quads[q]}
            allowed |= {model["holes"][p] for p in quads[q]}
            assert all(abs(lit) in allowed for lit in row["core"])
            assert row["clause"] == [-lit for lit in row["core"]]
            replay = row["independent_replay"]
            assert replay["status"] == "UNSAT" and row["core"] == replay["core"]
            assert set(row["core"]) <= set(replay["assumptions"])
            latest_core[candidate, q] = row["core"]
        elif row["kind"] == "geometry-resolution-lift":
            lifting = row["lifting"]
            assert lifting["original_core"] == latest_core[candidate, q]
            steps, preserved = replay_resolution(model, lifting, true)
            assert row["clause"] == lifting["lifted_clause"]
            latest_lift[candidate, q] = row["clause"]
            counts["new_resolution_steps"] += steps
            counts["new_negative_nontile_assumptions_preserved"] += preserved
        elif row["kind"] in ("exact-pattern-hole-context", "exact-hole-set-cardinality-context"):
            assert row["original_clause"] == latest_lift[candidate, q]
            assert all((lit > 0) != (abs(lit) in true) for lit in row["original_clause"])
            recomputed = search.compress_hole_context(model, q, row["original_clause"], true)
            assert recomputed is not None and all(row[key] == value for key, value in recomputed.items())
            hole_ids = {model["holes"][p] for p in quads[q]}
            residual = [lit for lit in row["original_clause"] if abs(lit) not in hole_ids]
            actual_ids = hole_ids & true
            if row["kind"] == "exact-pattern-hole-context":
                selected = [r for r in model["flags"][q] if r["flag"] in true]
                assert len(selected) == 1
                flag = selected[0]["flag"]
                assert actual_ids == {model["holes"][tuple(p)] for p in selected[0]["holes"]}
                guard = [-flag]
            else:
                k = len(actual_ids)
                assert k >= 4
                guard = [model["quadrant_count_bits"][q][k]] + [-v for v in sorted(actual_ids)]
            assert row["context_guard"] == guard
            assert row["clause"] == sorted(set(residual + guard))
            counts["new_compressed_contexts_verified"] += 1
        else:
            raise AssertionError(("Unknown current parent record kind", row["kind"]))
    with parent_path.open("rb") as stream:
        assert stream.read(len(raw)) == raw
    assert all(path.read_bytes() == source_bytes[name] for name, path in sources.items())
    receipt = {
        "schema": "a214294-general-search-integration-review-v1", "status": "PASS",
        "source_sha256": {name: sha256(data).hexdigest() for name, data in source_bytes.items()},
        "audit_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "unscoped_cnf_sha256": run["unscoped_interface_cnf_sha256"],
        "scoped_cnf_sha256": run["scoped_base_cnf_sha256"],
        "general_symmetry": sym.manifest(), "checks": dict(counts),
        "budget_coverage": {"directed_prior_budgets": len(budgets), "all_D4_orbits": 40,
                            "normalized_remaining_directed_budgets": len(normalized), "remaining_D4_orbits": 39,
                            "only_excluded_orbit": [3, 3, 3, 3, 3]},
        "seed_inputs": run["prior_seed_files"], "guarded_seed_parents": len(expected_seeds),
        "guarded_distinct_D4_seed_clauses": len(initial_images),
        "reviewed_parent_prefix": {"path": str(parent_path), "bytes": len(raw), "records": len(parents),
                                   "sha256": sha256(raw).hexdigest(), "kinds": dict(kinds),
                                   "candidate_assignments_checked": len(candidate_cache)},
        "compression_precondition": "The input clause must be false under the current checked assignment. The active caller satisfies this via BlockerLifter's explicit final assertion; the compression helper itself does not separately assert it.",
        "blocker_hole_scope": "BlockerLifter prefers cross_holes when that alias exists. This is sufficient: every absent interface tile meets a cross cell occupied by another selected tile or a genuine cross hole. Other hole literals are preserved.",
        "soundness_issues_found": [],
        "no_source_or_control_edits": True, "no_solver_calls": True,
        "original_core_UNSAT_certificates_not_regenerated": True, "no_Lean_kernel_check": True,
        "proof_file": str(BASE / "GENERAL_SEARCH_INTEGRATION_REVIEW.md"),
    }
    output = BASE / "general-search-integration-review.json"
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"receipt": str(output), **receipt}, indent=2))


if __name__ == "__main__":
    main()
