#!/usr/bin/env python3
"""Bounded fixed-assignment checks of the general interface relaxation."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent
STRATEGY = BASE.parent / "strategy"
sys.path.insert(0, "/tmp/w10-180210011b6a-packing/python-sat")
sys.path.insert(0, str(STRATEGY))
from pysat.solvers import Solver
import general_interface_model as general
import interface_model

BOARD = frozenset(product(range(35), repeat=2))
CROSS = frozenset((r, c) for r, c in BOARD if r == 17 or c == 17)
QUADS = tuple(frozenset((r, c) for r, c in BOARD if r != 17 and c != 17
                       and (r > 17) == (q >= 2) and (c > 17) == bool(q % 2)) for q in range(4))


def bbox_cells(t):
    r, c, a, b = t
    return frozenset({(r + a, c + k) for k in range(3)} | {(r + k, c + b) for k in range(3)})


def positive_check(model, tiles, holes, name, full_tile_count=None):
    assumptions = general.exact_assumptions(model, tiles, holes)
    assert len(assumptions) == 4954
    start = time.monotonic()
    with Solver(name="minisat22", bootstrap_with=model["clauses"], use_timer=True) as solver:
        solver.conf_budget(10000)
        result = solver.solve_limited(assumptions=assumptions)
        assert result is True, (name, result)
        assignment = solver.get_model()
        values = {abs(lit): lit > 0 for lit in assignment}
        assert len(values) == model["variables"]
        assert all(values[abs(lit)] == (lit > 0) for lit in assumptions)
        witness = general.verify(model, assignment)
        assert set(map(tuple, witness["holes"])) == set(holes)
        assert set(map(tuple, witness["tiles"])) == set(tiles)
        return {"name": name, "status": "SAT", "fixed_semantic_assumptions": len(assumptions),
                "all_assumptions_checked": True, "all_cnf_clauses_checked": True,
                "solver": "minisat22", "conflict_budget": 10000,
                "seconds": time.monotonic() - start, "solver_stats": solver.accum_stats(),
                "cnf_sha256": general.cnf_hash(model), "interface_tiles": len(tiles),
                "full_tile_count": full_tile_count, "holes": len(holes),
                "quadrant_holes": [row["hole_count"] for row in witness["quadrants"]],
                "cross_holes": len(witness["cross_holes"]),
                "selected_catalog_indices": [row["catalog_index"] for row in witness["quadrants"]],
                "scope": "Known full packing projection" if full_tile_count is not None else "Known interface relaxation only; no full packing asserted"}


def main():
    source_path = STRATEGY / "general_interface_model.py"
    source_raw = source_path.read_bytes()
    model15 = general.build()
    model20 = general.build(total_holes=20, normalize_small_corner=False)
    old = interface_model.build()
    assert model15["tiles"] == model20["tiles"] == old["tiles"]
    assert len(model15["holes"]) == len(model20["holes"]) == 1225
    assert model15["holes"] == model20["holes"]
    assert model15["covered"] == model20["covered"]
    assert all(len(row) == 16 for row in model15["quadrant_count_bits"])
    assert all(len(row) == 21 for row in model20["quadrant_count_bits"])
    assert len(model15["cross_count_bits"]) == 16 and len(model20["cross_count_bits"]) == 21
    assert all(len(rows) == 662 and Counter(row["hole_count"] for row in rows) == {2: 4, 3: 658}
               for rows in model15["flags"])

    candidate_path = STRATEGY / "lazy-results/component-clean-candidate.json"
    candidate_raw = candidate_path.read_bytes()
    candidate = json.loads(candidate_raw)
    assert candidate["candidate"] == 226
    witness = candidate["witness"]
    candidate_tiles = tuple(map(tuple, witness["tiles"]))
    candidate_holes = frozenset(map(tuple, witness["proposed_full_board_holes"]))
    records = [positive_check(model15, candidate_tiles, candidate_holes, "saved_C3333X3_interface_candidate_226")]

    global_path = BASE / "release-0937/global-controls.json"
    global_raw = global_path.read_bytes()
    global_controls = json.loads(global_raw)
    lookup = {bbox_cells(t): t for t in product(range(33), range(33), (0, 2), (0, 2))}
    assert len(lookup) == 4356
    for index, record in enumerate(global_controls):
        occupied = set()
        canonical = []
        for r, c, i, j in record["tiles"]:
            assert i in (-1, 1) and j in (-1, 1)
            footprint = frozenset(((r + i, c + j), (r, c + j), (r - i, c + j),
                                   (r + i, c), (r + i, c - j)))
            assert len(footprint) == 5 and footprint <= BOARD and occupied.isdisjoint(footprint)
            canonical.append(lookup[footprint])
            occupied.update(footprint)
        holes = BOARD - occupied
        assert len(canonical) == 241 and len(holes) == 20
        assert holes == set(map(tuple, record["holes"]))
        interface_tiles = tuple(t for t in canonical if bbox_cells(t) & CROSS)
        expected = ((3, 5, 4, 6), (4, 6, 3, 5))[index]
        assert tuple(len(holes & q) for q in QUADS) == expected
        records.append(positive_check(model20, interface_tiles, holes,
                                      f"published_241_tile_board_{index}", full_tile_count=241))

    # The four two-hole cases in each corner exercise the newly included
    # selectors locally without launching an unconstrained whole-board search.
    local_selector_checks = []
    for q, rows in enumerate(model15["flags"]):
        flags = {row["flag"] for row in rows}
        clauses = [cl for cl in model15["clauses"] if any(abs(lit) in flags for lit in cl)]
        allowed = flags | {model15["holes"][p] for p in QUADS[q]} | set(model15["quadrant_count_bits"][q])
        assert all(set(map(abs, cl)) <= allowed for cl in clauses)
        for row in rows:
            if row["hole_count"] != 2:
                continue
            hole_set = set(map(tuple, row["holes"]))
            true = {row["flag"]} | {model15["holes"][p] for p in hole_set}
            true |= set(model15["quadrant_count_bits"][q][:2])
            assert all(any((lit > 0) == (abs(lit) in true) for lit in cl) for cl in clauses)
            local_selector_checks.append({"quadrant": q, "catalog_index": row["catalog_index"],
                                          "clauses_checked": len(clauses), "status": "PASS"})
    assert len(local_selector_checks) == 16

    # Explicit physically overlapping interface tiles must be impossible even
    # without fixing any other semantic variables.
    first, second = 1, 2
    overlap = bbox_cells(model15["tiles"][first - 1]) & bbox_cells(model15["tiles"][second - 1])
    assert overlap and [-first, -second] in model15["clauses"]
    start = time.monotonic()
    with Solver(name="minisat22", bootstrap_with=model15["clauses"], use_timer=True) as solver:
        solver.conf_budget(1000)
        verdict = solver.solve_limited(assumptions=[first, second])
        assert verdict is False
        negative = {"name": "two_overlapping_interface_tiles", "status": "UNSAT", "tile_variables": [first, second],
                    "overlap_cells": sorted(overlap), "explicit_exclusion_clause": [-first, -second],
                    "core": solver.get_core(), "seconds": time.monotonic() - start,
                    "solver": "minisat22", "conflict_budget": 1000, "solver_stats": solver.accum_stats()}

    assert source_path.read_bytes() == source_raw
    receipt = {
        "schema": "a214294-general-interface-controls-v1", "status": "PASS",
        "model_source_sha256": sha256(source_raw).hexdigest(),
        "control_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_pin": "495a5e2f373c278093b098f5fce14fea72b1bca0",
        "candidate_226_sha256": sha256(candidate_raw).hexdigest(),
        "published_global_controls_sha256": sha256(global_raw).hexdigest(),
        "stable_first756_tile_ids_match_original_interface": True,
        "models": [{"total_holes": m["total_holes"], "normalize_small_corner": m["normalize_small_corner"],
                    "variables": m["variables"], "clauses": len(m["clauses"]), "cnf_sha256": general.cnf_hash(m),
                    "metadata": m["metadata"]} for m in (model15, model20)],
        "positive_controls": records, "local_two_hole_selector_controls": local_selector_checks,
        "negative_overlap_control": negative,
        "all_positive_searches_fully_fixed_semantically": True,
        "no_unconstrained_research_search": True,
        "no_Lean_kernel_check": True,
        "full_problem_solved": False,
    }
    target = BASE / "general-interface-controls.json"
    target.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"receipt": str(target), **receipt}, indent=2))


if __name__ == "__main__":
    main()
