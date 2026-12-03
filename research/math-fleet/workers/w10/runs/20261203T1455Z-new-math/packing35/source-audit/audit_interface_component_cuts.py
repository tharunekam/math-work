#!/usr/bin/env python3
"""Independent finite-geometry audit; no SAT solver or shared-file writes."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent
STRATEGY = BASE.parent / "strategy"
sys.path.insert(0, str(STRATEGY))
import interface_model

EXPECTED_BASE = "b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de"
EXPECTED_CUTS = "699b1a84619a2b520ebc62b3755928941cf4e35f113a9ed1f690bd0b546a029c"
BOARD = frozenset(product(range(35), repeat=2))
CROSS = frozenset((r, c) for r, c in BOARD if r == 17 or c == 17)
QUADS = tuple(frozenset((r, c) for r, c in BOARD
                       if (r > 17) == (q >= 2) and (c > 17) == bool(q % 2)
                       and r != 17 and c != 17) for q in range(4))
PLACEMENTS = tuple(product(range(33), range(33), (0, 2), (0, 2)))


def cells(t):
    r, c, a, b = t
    assert 0 <= r <= 32 and 0 <= c <= 32 and a in (0, 2) and b in (0, 2)
    return frozenset((r + i, c + j) for i, j in product(range(3), repeat=2)
                     if i == a or j == b)


def neighbors(points):
    return {(r + dr, c + dc) for r, c in points
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1))}


def components(points):
    todo = set(points)
    found = []
    while todo:
        seed = min(todo)
        todo.remove(seed)
        component, stack = {seed}, [seed]
        while stack:
            p = stack.pop()
            for neighbor in neighbors({p}) & todo:
                todo.remove(neighbor)
                component.add(neighbor)
                stack.append(neighbor)
        found.append(frozenset(component))
    return found


def score(points):
    totals = [0] * 4
    for r, c in points:
        weight = [(-1 if c % 2 else 1) * ((r % 3 == i) - (r % 3 == 2)) for i in (0, 1)]
        weight += [(-1 if r % 2 else 1) * ((c % 3 == i) - (c % 3 == 2)) for i in (0, 1)]
        totals = [a + b for a, b in zip(totals, weight)]
    return tuple(totals)


def pattern_cells(q, pattern):
    result = set()
    for code in pattern:
        r, c = divmod(code, 64)
        assert 0 <= r < 17 and 0 <= c < 17
        result.add((34 - r if q >= 2 else r, 34 - c if q % 2 else c))
    assert len(result) == len(pattern)
    return frozenset(result)


def sat(clause, true):
    return any((lit > 0) == (abs(lit) in true) for lit in clause)


def audit_cap2_totalizer():
    checks = 0
    for an, bn in product((1, 2), repeat=2):
        clauses = []
        t = interface_model.Totalizer(an + bn, clauses, cap=2)
        a = list(range(1, an + 1))
        b = list(range(an + 1, an + bn + 1))
        out = t.merge(a, b)
        for ac, bc in product(range(an + 1), range(bn + 1)):
            for obits in product((False, True), repeat=len(out)):
                values = {v: i < ac for i, v in enumerate(a)}
                values.update({v: i < bc for i, v in enumerate(b)})
                values.update(zip(out, obits))
                true = {v for v, bit in values.items() if bit}
                expected = tuple(i < min(ac + bc, 2) for i in range(len(out)))
                assert all(sat(cl, true) for cl in clauses) == (obits == expected)
                checks += 1
    return checks


def main():
    paths = {
        "interface_model": STRATEGY / "interface_model.py",
        "interface_metadata": STRATEGY / "interface-model.json",
        "interface_result": STRATEGY / "interface-result.json",
        "component_cuts": STRATEGY / "interface-component-cuts.json",
        "signed_model": STRATEGY / "signed_model.py",
        "catalog": BASE / "release-0937/local-controls.json",
        "totalizer": BASE.parent / "totalizer_model.py",
    }
    raw = {name: path.read_bytes() for name, path in paths.items()}
    hashes = {name: sha256(data).hexdigest() for name, data in raw.items()}
    assert hashes["component_cuts"] == EXPECTED_CUTS
    metadata = json.loads(raw["interface_metadata"])
    result = json.loads(raw["interface_result"])
    cut_document = json.loads(raw["component_cuts"])
    assert metadata["source_sha256"] == hashes["interface_model"]
    assert metadata["catalog_sha256"] == hashes["catalog"]
    assert metadata["input_sha256"] == cut_document["base_cnf_sha256"] == result["input_sha256"] == EXPECTED_BASE

    model = interface_model.build()
    digest = sha256(f"p cnf {model['variables']} {len(model['clauses'])}\n".encode())
    for clause in model["clauses"]:
        digest.update((" ".join(map(str, clause)) + " 0\n").encode())
    assert digest.hexdigest() == EXPECTED_BASE
    assert model["variables"] == metadata["variables"] == 11258
    assert len(model["clauses"]) == metadata["clauses"] == 75228

    footprints = {t: cells(t) for t in PLACEMENTS}
    assert len(footprints) == 4356
    for footprint in footprints.values():
        assert len(footprint) == 5 and footprint <= BOARD
        assert len(components(footprint)) == 1
        assert score(footprint) == (0, 0, 0, 0)
        assert (not footprint.isdisjoint(CROSS)) == (not any(footprint <= q for q in QUADS))
    expected_tiles = tuple(t for t in PLACEMENTS if footprints[t] & CROSS)
    assert tuple(model["tiles"]) == expected_tiles and len(expected_tiles) == 756
    id_to_tile = dict(enumerate(expected_tiles, 1))
    tile_to_id = {t: i for i, t in id_to_tile.items()}
    all_interface_cells = set().union(*(footprints[t] for t in expected_tiles))
    assert len(all_interface_cells) == 325 and set(model["covered"]) == all_interface_cells
    assert set(model["cross_holes"]) == CROSS and len(CROSS) == 69
    assert all(len(q & all_interface_cells) == 64 and score(q) == (1, 1, 1, 1) for q in QUADS)
    catalog = json.loads(raw["catalog"])
    triples = [(i, row[0]) for i, row in enumerate(catalog) if len(row[0]) == 3]
    assert len(triples) == 658
    assert len({tuple(p) for i, p in triples}) == 658
    flag_table = {}
    for q in range(4):
        assert len(model["flags"][q]) == 658
        for row, (index, pattern) in zip(model["flags"][q], triples):
            h = pattern_cells(q, pattern)
            assert row["catalog_index"] == index
            assert set(map(tuple, row["holes"])) == h <= QUADS[q]
            assert tuple(row["score"]) == score(h)
            flag_table[q, index] = (row["flag"], h)
    cap2_checks = audit_cap2_totalizer()

    log_path = Path(result["log"])
    log_raw = log_path.read_bytes()
    assert sha256(log_raw).hexdigest() == result["log_sha256"]
    values = {}
    for line in log_raw.decode().splitlines():
        if not line.startswith("v "):
            continue
        for word in line[2:].split():
            lit = int(word)
            if not lit:
                continue
            if abs(lit) in values:
                assert values[abs(lit)] == (lit > 0)
            values[abs(lit)] = lit > 0
    assert set(values) == set(range(1, model["variables"] + 1))
    true = {v for v, bit in values.items() if bit}
    assert all(sat(clause, true) for clause in model["clauses"])
    witness = result["witness"]
    selected_tiles = tuple(tuple(t) for t in witness["tiles"])
    assert set(selected_tiles) == {t for i, t in id_to_tile.items() if i in true}
    used = {}
    for t in selected_tiles:
        for p in footprints[t]:
            assert p not in used
            used[p] = tile_to_id[t]
    assert len(used) == 5 * len(selected_tiles) == 215
    cross_holes = CROSS - set(used)
    assert cross_holes == set(map(tuple, witness["cross_holes"])) and len(cross_holes) == 3
    for p, v in model["covered"].items():
        assert (v in true) == (p in used)
    for p, v in model["cross_holes"].items():
        assert (v in true) == (p in cross_holes)

    quadrant_rows = {row["quadrant"]: row for row in witness["quadrants"]}
    residual_components = {}
    for q, row in quadrant_rows.items():
        flag, holes = flag_table[q, row["catalog_index"]]
        assert {f["flag"] for f in model["flags"][q] if f["flag"] in true} == {flag}
        assert holes == set(map(tuple, row["holes"])) and not holes & set(used)
        cover = QUADS[q] & set(used)
        assert len(cover) % 5 == 1
        assert tuple(a + b for a, b in zip(score(cover), score(holes))) == (1, 1, 1, 1)
        residual_components[q] = components(QUADS[q] - set(used) - holes)

    verified_cuts = []
    strengthenings = []
    for index, cut in enumerate(cut_document["cuts"]):
        q = cut["quadrant"]
        region = frozenset(map(tuple, cut["cells"]))
        flag, holes = flag_table[q, cut["catalog_index"]]
        assert region in residual_components[q]
        assert region <= QUADS[q] and not region & (holes | set(used))
        assert cut["pattern_flag"] == flag and flag in true
        assert cut["area"] == len(region) and cut["area_mod5"] == len(region) % 5
        assert tuple(cut["signed_score"]) == score(region)
        assert len(region) % 5 or score(region) != (0, 0, 0, 0)
        boundary = (neighbors(region) & BOARD) - region
        tile_ids, hole_vars, pattern_boundary = set(), set(), set()
        for p in boundary:
            if p in holes:
                pattern_boundary.add(p)
            elif p in used:
                tile_ids.add(used[p])
            else:
                assert p in cross_holes
                hole_vars.add(model["cross_holes"][p])
        assert sorted(tile_ids) == cut["selected_tile_blockers"]
        assert sorted(hole_vars) == cut["cross_hole_blocker_variables"]
        assert sorted(pattern_boundary) == list(map(tuple, cut["pattern_boundary_holes"]))
        blocked_tile_cells = set().union(*(footprints[id_to_tile[i]] for i in tile_ids))
        assert blocked_tile_cells.isdisjoint(region)
        assert all(i in true for i in tile_ids | hole_vars)
        fixed_cross_holes = {p for p, v in model["cross_holes"].items() if v in hole_vars}
        blockers = blocked_tile_cells | fixed_cross_holes | pattern_boundary
        assert boundary <= blockers
        crossing = [t for t in PLACEMENTS if footprints[t] & region and not footprints[t] <= region]
        assert all(footprints[t] & blockers for t in crossing)
        clause = [-flag] + [-i for i in sorted(tile_ids)] + [-i for i in sorted(hole_vars)]
        assert clause == cut["clause"] and not sat(clause, true)
        proof_row = {
            "cut_index": index,
            "quadrant": q,
            "catalog_index": cut["catalog_index"],
            "region": sorted(region),
            "region_area": len(region),
            "region_signed_score": score(region),
            "in_board_boundary": sorted(boundary),
            "boundary_cross_cells": sorted(boundary & CROSS),
            "selected_tile_blockers": sorted(tile_ids),
            "selected_tile_blocker_footprints": {str(i): sorted(footprints[id_to_tile[i]]) for i in sorted(tile_ids)},
            "fixed_cross_holes": sorted(fixed_cross_holes),
            "pattern_boundary_holes": sorted(pattern_boundary),
            "all_boundary_points_blocked": True,
            "all_blocker_tiles_disjoint_from_region": True,
            "legal_placements_crossing_region_boundary": len(crossing),
            "crossing_placements_avoiding_blockers": 0,
            "clause": clause,
            "falsified_by_original_interface_witness": True,
            "semantic_status": "Necessary for any full C3333X3 extension; not implied by the relaxed interface CNF alone.",
        }
        if not pattern_boundary:
            fixed_blockers = blocked_tile_cells | fixed_cross_holes
            assert boundary <= fixed_blockers
            assert all(footprints[t] & fixed_blockers for t in crossing)
            good_indices, good_flags = [], []
            for candidate_index, pattern in triples:
                candidate_flag, candidate_holes = flag_table[q, candidate_index]
                remaining = region - candidate_holes
                if len(remaining) % 5 == 0 and score(remaining) == (0, 0, 0, 0):
                    good_indices.append(candidate_index)
                    good_flags.append(candidate_flag)
            strengthened = good_flags + [-i for i in sorted(tile_ids)] + [-i for i in sorted(hole_vars)]
            assert not sat(strengthened, true)
            strengthening = {
                "original_cut_index": index,
                "quadrant": q,
                "region": sorted(region),
                "patterns_examined": 658,
                "admissible_catalog_indices": good_indices,
                "admissible_flags": good_flags,
                "selected_tile_blockers": sorted(tile_ids),
                "cross_hole_blocker_variables": sorted(hole_vars),
                "clause": strengthened,
                "boundary_independent_of_corner_pattern": True,
                "all_possible_crossing_tiles_blocked_without_pattern_holes": True,
                "requires_exactly_one_of_the_658_three_hole_patterns": True,
                "installed_in_shared_encoder": False,
            }
            strengthenings.append(strengthening)
            proof_row["strengthening_available"] = True
        else:
            proof_row["strengthening_available"] = False
        verified_cuts.append(proof_row)

    assert len(verified_cuts) == 11 and len(strengthenings) == 7
    assert [len(s["admissible_catalog_indices"]) for s in strengthenings] == [3, 1, 4, 0, 2, 0, 0]
    assert all(path.read_bytes() == raw[name] for name, path in paths.items()), "Shared inputs changed during audit."
    destination = BASE / "component-cut-audit"
    destination.mkdir(exist_ok=True)
    # Preserve the exact reviewed inputs rather than depending on a mutable
    # search artifact. These copies are inside this auditor's own directory.
    inputs = destination / "inputs"
    inputs.mkdir(exist_ok=True)
    for name in ("component_cuts", "interface_metadata", "interface_result", "interface_model", "signed_model"):
        (inputs / paths[name].name).write_bytes(raw[name])
    detailed = {
        "schema": "a214294-independent-interface-component-audit-v1",
        "case": "C3333X3: exactly three genuine holes in every quadrant and in the cross",
        "base_cnf_sha256": EXPECTED_BASE,
        "source_sha256": hashes,
        "cuts": verified_cuts,
        "audited_all_catalog_strengthenings": strengthenings,
        "no_solver_calls": True,
        "no_shared_encoder_modifications": True,
    }
    detail_path = destination / "details.json"
    detail_path.write_text(json.dumps(detailed, indent=2) + "\n")
    receipt = {
        "schema": "a214294-independent-interface-component-receipt-v1",
        "judgment": "PASS for all 11 pinned cuts and the stated seven all-catalog strengthenings, within the C3333X3 full-extension semantics",
        "base_cnf_sha256": EXPECTED_BASE,
        "original_cuts_sha256": EXPECTED_CUTS,
        "source_sha256": hashes,
        "interface_variables": 11258,
        "interface_clauses": 75228,
        "original_interface_witness_satisfies_all_clauses": True,
        "original_witness_is_not_a_whole_board_packing": True,
        "all_legal_connected_zero_score_tiles_checked": 4356,
        "interface_placements_checked": 756,
        "quad_internal_placements_checked": 3600,
        "cap2_totalizer_truth_assignments_checked": cap2_checks,
        "selector_patterns_checked": 4 * 658,
        "closed_boundary_cuts_checked": 11,
        "catalog_alternatives_checked_for_strengthenings": 7 * 658,
        "admissible_catalog_indices_by_original_cut": {str(s["original_cut_index"]): s["admissible_catalog_indices"] for s in strengthenings},
        "pure_blocker_clauses": [s["clause"] for s in strengthenings if not s["admissible_flags"]],
        "details_file": str(detail_path),
        "details_sha256": sha256(detail_path.read_bytes()).hexdigest(),
        "audit_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "proof_file": str(BASE / "COMPONENT_CUTS_AUDIT.md"),
        "caveats": [
            "The interface selector specifies the exact actual corner holes in a full extension; the relaxed CNF alone does not tile other corner cells.",
            "These cuts are semantic consequences of full extension, not RUP consequences of the original relaxed CNF.",
            "The unguarded 658-pattern strengthening is specific to an exactly-three-hole corner. General corner budgets require their own case guards and admissible pattern alternatives.",
            "A boundary that is not closed requires additional literals or a different proof; the present audit found no open boundary in the pinned cuts.",
        ],
        "no_solver_calls": True,
        "no_Lean_kernel_check": True,
        "full_problem_solved": False,
    }
    receipt_path = destination / "receipt.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
