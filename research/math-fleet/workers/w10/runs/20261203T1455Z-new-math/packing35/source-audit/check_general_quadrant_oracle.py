#!/usr/bin/env python3
"""Independent geometry review and bounded controls for the general oracle."""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent
STRATEGY = BASE.parent / "strategy"
sys.path.insert(0, str(STRATEGY))
import general_interface_model as general
from general_quadrant_oracle import GeneralQuadrantOracle

BOARD = frozenset(product(range(35), repeat=2))
CROSS = frozenset(p for p in BOARD if p[0] == 17 or p[1] == 17)
QUADS = tuple(frozenset((r, c) for r, c in BOARD if r != 17 and c != 17
                       and (r > 17) == (q >= 2) and (c > 17) == bool(q % 2)) for q in range(4))
FULL_TILES = tuple(product(range(33), range(33), (0, 2), (0, 2)))
CONFLICT_BUDGET = 25000


def cells(t):
    r, c, a, b = t
    assert 0 <= r <= 32 and 0 <= c <= 32 and a in (0, 2) and b in (0, 2)
    return frozenset({(r + a, c + k) for k in range(3)} | {(r + k, c + b) for k in range(3)})


FOOTPRINTS = {t: cells(t) for t in FULL_TILES}
BY_FOOTPRINT = {points: t for t, points in FOOTPRINTS.items()}
assert len(BY_FOOTPRINT) == 4356


def check_physical(tiles):
    used = set()
    assert len(set(tiles)) == len(tiles)
    for t in tiles:
        footprint = FOOTPRINTS[t]
        assert len(footprint) == 5 and footprint <= BOARD and used.isdisjoint(footprint)
        used.update(footprint)
    return frozenset(used)


def reference_part(model, q):
    """Build each cell's alternatives directly from independently made cells."""
    shared = [(v, tuple(t)) for v, t in enumerate(model["tiles"], 1) if FOOTPRINTS[tuple(t)] & QUADS[q]]
    internal = [t for t in FULL_TILES if FOOTPRINTS[t] <= QUADS[q]]
    assert len(shared) == 252 and len(internal) == 900
    assert {t for v, t in shared} | set(internal) == {t for t in FULL_TILES if FOOTPRINTS[t] & QUADS[q]}
    private = {model["variables"] + 1 + index: t for index, t in enumerate(internal)}
    clauses = []
    for p in sorted(QUADS[q]):
        choices = [v for v, t in shared if p in FOOTPRINTS[t]]
        choices += [v for v, t in private.items() if p in FOOTPRINTS[t]]
        choices.append(model["holes"][p])
        clauses.append(choices)
        clauses.extend([-a, -b] for a, b in combinations(choices, 2))
    variables = model["variables"] + 900
    digest = sha256(f"p cnf {variables} {len(clauses)}\n".encode())
    for clause in clauses:
        digest.update((" ".join(map(str, clause)) + " 0\n").encode())
    return {"variables": variables, "clauses": clauses, "internal_vars": private,
            "interface_ids": [v for v, t in shared],
            "hole_ids": [model["holes"][p] for p in sorted(QUADS[q])], "cnf_sha256": digest.hexdigest()}


def true_assignment(model, interface_tiles, holes):
    lookup = {tuple(t): v for v, t in enumerate(model["tiles"], 1)}
    assert all(t in lookup for t in interface_tiles)
    return {lookup[t] for t in interface_tiles} | {model["holes"][p] for p in holes}


def validate_result(oracle, q, true, result):
    part = oracle.parts[q]
    variables = part["interface_ids"] + part["hole_ids"]
    assumptions = [v if v in true else -v for v in variables]
    assert len(assumptions) == len(set(map(abs, assumptions))) == 541
    assert oracle.assumptions(q, true) == assumptions
    assert result["cnf_sha256"] == part["cnf_sha256"] and result["quadrant"] == q
    if result["status"] == "SAT":
        expected_holes = {p for p in QUADS[q] if oracle.model["holes"][p] in true}
        assert set(map(tuple, result["holes"])) == expected_holes
        private = tuple(map(tuple, result["interior_tiles"]))
        assert all(t in FOOTPRINTS and FOOTPRINTS[t] <= QUADS[q] for t in private)
        all_selected_interfaces = tuple(tuple(t) for v, t in enumerate(oracle.model["tiles"], 1) if v in true)
        used = check_physical(all_selected_interfaces + private)
        assert used & QUADS[q] == QUADS[q] - expected_holes
        assert len(private) * 5 == len(QUADS[q] - expected_holes - check_physical(all_selected_interfaces))
        return {"assumption_count": 541, "full_footprints_independently_checked": True,
                "exact_quadrant_coverage_independently_checked": True,
                "private_tile_count": len(private)}
    if result["status"] == "UNSAT":
        assert result["assumptions"] == assumptions
        initial = result["core_before_independent_replay"]
        replay = result["independent_replay"]
        assert set(initial) <= set(assumptions)
        assert replay["status"] == "UNSAT" and replay["solver"] == "minisat22"
        assert replay["assumptions"] == initial and replay["cnf_sha256"] == part["cnf_sha256"]
        core = result["core"]
        assert core == replay["core"] and set(core) <= set(initial)
        assert len(core) == len(set(core)) and all(abs(lit) in variables for lit in core)
        assert all((lit > 0) == (abs(lit) in true) for lit in core)
        clause = result["learned_clause"]
        assert clause == [-lit for lit in core]
        assert all((lit > 0) != (abs(lit) in true) for lit in clause)
        assert all(abs(lit) <= oracle.model["variables"] for lit in clause)
        tile_ids = set(part["interface_ids"])
        hole_ids = set(part["hole_ids"])
        return {"assumption_count": 541, "core_literal_signs_and_ids_checked": True,
                "independent_bounded_replay": "UNSAT", "learned_clause_is_negated_core": True,
                "core_length": len(core),
                "positive_tile_assumptions": sum(lit > 0 and lit in tile_ids for lit in core),
                "negative_tile_assumptions": sum(lit < 0 and -lit in tile_ids for lit in core),
                "positive_hole_assumptions": sum(lit > 0 and lit in hole_ids for lit in core),
                "negative_hole_assumptions": sum(lit < 0 and -lit in hole_ids for lit in core)}
    assert result["status"] in ("UNKNOWN", "UNKNOWN_CORE_REPLAY")
    return {"assumption_count": 541, "accepted_as_rejection": False}


def run_case(oracle, q, true, label, expect_sat=None):
    result = oracle.check(q, true, conflict_budget=CONFLICT_BUDGET, verify_core=True)
    audit = validate_result(oracle, q, true, result)
    if expect_sat is not None:
        assert (result["status"] == "SAT") == expect_sat, (label, q, result["status"])
    print(json.dumps({"control": label, "quadrant": q, "status": result["status"],
                      "seconds": result["seconds"], "core_length": len(result.get("core", []))}), flush=True)
    return {"label": label, "result": result, "independent_audit": audit}


def main():
    source_path = STRATEGY / "general_quadrant_oracle.py"
    source_raw = source_path.read_bytes()
    model = general.build()
    source_inputs = {}
    records = []
    composed_controls = []
    with GeneralQuadrantOracle(model) as oracle:
        geometry_checks = []
        for q, part in enumerate(oracle.parts):
            reference = reference_part(model, q)
            for key in ("variables", "clauses", "interface_ids", "hole_ids", "internal_vars", "cnf_sha256"):
                assert part[key] == reference[key], (q, key)
            allowed = set(part["interface_ids"] + part["hole_ids"]) | set(part["internal_vars"])
            assert all(set(map(abs, clause)) <= allowed for clause in part["clauses"])
            assert all((all(lit > 0 for lit in clause) or (len(clause) == 2 and all(lit < 0 for lit in clause)))
                       for clause in part["clauses"])
            geometry_checks.append({"quadrant": q, "exact_reference_cnf_match": True,
                                    "variables": part["variables"], "clauses": len(part["clauses"]),
                                    "cnf_sha256": part["cnf_sha256"], "interface_tiles": 252,
                                    "private_tiles": 900, "actual_hole_variables": 289,
                                    "pattern_or_budget_literals_present": False})

        global_path = BASE / "release-0937/global-controls.json"
        raw = global_path.read_bytes()
        source_inputs[str(global_path)] = sha256(raw).hexdigest()
        for index, record in enumerate(json.loads(raw)):
            tiles = []
            for r, c, i, j in record["tiles"]:
                footprint = frozenset(((r + i, c + j), (r, c + j), (r - i, c + j), (r + i, c), (r + i, c - j)))
                tiles.append(BY_FOOTPRINT[footprint])
            used = check_physical(tuple(tiles))
            holes = BOARD - used
            assert len(tiles) == 241 and len(holes) == 20
            assert holes == set(map(tuple, record["holes"]))
            interface_tiles = tuple(t for t in tiles if FOOTPRINTS[t] & CROSS)
            true = true_assignment(model, interface_tiles, holes)
            answers = []
            for q in range(4):
                checked = run_case(oracle, q, true, f"published_241_board_{index}", expect_sat=True)
                records.append(checked)
                answers.append(checked["result"])
            composed = oracle.compose(true, answers, expected_holes=20)
            composed_tiles = tuple(map(tuple, composed["tiles"]))
            actual = check_physical(composed_tiles)
            assert len(composed_tiles) == 241 and BOARD - actual == holes
            assert composed["verified"] and composed["tile_count"] == 241
            composed_controls.append({"source_board": index, "returned_geometry_independently_verified": True,
                                      "composition": composed})

        prior_path = BASE / "release-0937/prior-controls.json"
        raw = prior_path.read_bytes()
        source_inputs[str(prior_path)] = sha256(raw).hexdigest()
        prior = json.loads(raw)
        for pattern_index in range(4):
            row = prior[f"corner17-pattern{pattern_index}"]
            original_tiles = tuple(map(tuple, row["tiles"]))
            original_used = check_physical(original_tiles)
            original_holes = QUADS[0] - original_used
            assert len(original_holes) == 2 and original_holes == set(map(tuple, row["holes_by_group"][0]))
            assert all(FOOTPRINTS[t] & QUADS[0] for t in original_tiles)
            for q in range(4):
                def reflected(p):
                    r, c = p
                    return (34 - r if q >= 2 else r, 34 - c if q % 2 else c)
                tiles = tuple(BY_FOOTPRINT[frozenset(reflected(p) for p in FOOTPRINTS[t])] for t in original_tiles)
                used = check_physical(tiles)
                holes = frozenset(reflected(p) for p in original_holes)
                assert QUADS[q] - used == holes
                interface_tiles = tuple(t for t in tiles if FOOTPRINTS[t] & CROSS)
                true = true_assignment(model, interface_tiles, holes)
                records.append(run_case(oracle, q, true, f"two_hole_corner_pattern_{pattern_index}", expect_sat=True))

        negative_candidates = [
            ("initial_bad_interface", STRATEGY / "interface-result.json"),
            ("component_clean_candidate_226", STRATEGY / "lazy-results/component-clean-candidate.json"),
        ]
        rejection_summary = []
        for label, path in negative_candidates:
            raw = path.read_bytes()
            source_inputs[str(path)] = sha256(raw).hexdigest()
            witness = json.loads(raw)["witness"]
            interface_tiles = tuple(map(tuple, witness["tiles"]))
            check_physical(interface_tiles)
            holes = frozenset(map(tuple, witness["proposed_full_board_holes"]))
            true = true_assignment(model, interface_tiles, holes)
            answers = []
            for q in range(4):
                checked = run_case(oracle, q, true, label)
                records.append(checked)
                answers.append(checked["result"])
            rejected = [q for q, answer in enumerate(answers) if answer["status"] == "UNSAT"]
            statuses = [answer["status"] for answer in answers]
            summary = {"candidate": label, "quadrant_statuses": statuses,
                       "independently_rejected_quadrants": rejected, "candidate_rejected": bool(rejected)}
            if all(answer["status"] == "SAT" for answer in answers):
                composed = oracle.compose(true, answers, expected_holes=15)
                summary["unexpected_verified_full_packing"] = composed
            rejection_summary.append(summary)
            assert rejected, (label, "No independently verified quadrant rejection within bound", statuses)

        assert source_path.read_bytes() == source_raw, "Oracle source changed during audit"
        receipt = {"schema": "a214294-general-quadrant-oracle-controls-v1", "status": "PASS",
                   "oracle_source_sha256": sha256(source_raw).hexdigest(),
                   "control_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
                   "source_inputs_sha256": source_inputs, "manifest": oracle.manifest(),
                   "independent_exact_cover_reconstruction": geometry_checks,
                   "budget_independence_control": "The oracle uses the 15-hole master's semantic map, yet accepts and composes both 20-hole physical boards; no master-budget clauses enter its subproblems.",
                   "positive_full_board_quadrant_controls": 8,
                   "positive_two_hole_corner_controls": 16,
                   "negative_interface_quadrant_queries": 8,
                   "conflict_budget_per_primary_and_independent_call": CONFLICT_BUDGET,
                   "records": records, "full_board_composition_controls": composed_controls,
                   "rejected_candidates": rejection_summary,
                   "all_SAT_answers_have_independently_checked_full_footprints": True,
                   "all_UNSAT_cores_have_independent_bounded_MiniSat_replay": True,
                   "all_core_signs_and_semantic_IDs_checked": True,
                   "no_oracle_modification": True, "no_master_search": True,
                   "no_Lean_kernel_check": True, "full_problem_solved": False}
    output = BASE / "general-quadrant-oracle-controls.json"
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"receipt": str(output), "status": receipt["status"],
                      "positive_full_board_quadrants": 8, "positive_two_hole_corners": 16,
                      "rejected_candidates": rejection_summary,
                      "oracle_source_sha256": receipt["oracle_source_sha256"]}, indent=2), flush=True)


if __name__ == "__main__":
    main()
