#!/usr/bin/env python3
"""Finite geometry controls for the proposed, uncompiled physical symmetries.

This independently constructs the pinned vCells footprints, checks all legal
placements and their complete overlap graph, and checks explicit physical
packing controls. It does not interpret Lean proof terms or run SAT/Lean.
"""
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def tile(i, j, a, b):
    return frozenset({(i + 2 * a, j + k) for k in range(3)}
                     | {(i + k, j + 2 * b) for k in range(3)})


def transpose(point):
    r, c = point
    return c, r


def reflect(point):
    r, c = point
    return (34 - r if r < 35 else r), c


def rotate(point):
    return reflect(transpose(point))


def image(function, cells):
    return frozenset(map(function, cells))


def main():
    geometry = ROOT / "hosted-lean-review-v4/derived/Geometry35.lean"
    statement = ROOT / "hosted-lean-review-v4/reference/pinned-statement.lean"
    source = HERE / "PhysicalSymmetry35Review.lean"
    assert digest(geometry) == "9a16f0da93d20fb2c068d88391e34da84ddad9b6040b1166c40b8cfdb44d915e"
    assert digest(statement) == "25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5"
    board = frozenset(product(range(35), repeat=2))
    extended_control = list(product(range(71), repeat=2))
    for point in extended_control:
        assert transpose(transpose(point)) == point
        assert reflect(reflect(point)) == point
        assert (transpose(point) in board) == (point in board)
        assert (reflect(point) in board) == (point in board)
    corners = [frozenset((r, c) for r, c in board
                        if (17 < r if south else r < 17)
                        and (17 < c if east else c < 17))
               for south, east in [(False, False), (False, True), (True, False), (True, True)]]
    assert [len(corner) for corner in corners] == [289] * 4
    cross = board - frozenset().union(*corners)
    assert len(cross) == 69 and cross == {(r, c) for r, c in board if r == 17 or c == 17}
    parameters = list(product(range(33), range(33), range(2), range(2)))
    shapes = [tile(*entry) for entry in parameters]
    assert len(shapes) == len(set(shapes)) == 4356
    assert all(len(shape) == 5 and shape <= board for shape in shapes)
    ids = {shape: index for index, shape in enumerate(shapes)}
    specifications = [
        ("transpose", transpose, lambda i, j, a, b: (j, i, b, a), [0, 2, 1, 3]),
        ("reflect_rows", reflect, lambda i, j, a, b: (32 - i, j, 1 - a, b), [2, 3, 0, 1]),
        ("rotate90_reflection_after_transpose", rotate,
         lambda i, j, a, b: (32 - j, i, 1 - b, a), [1, 3, 0, 2]),
    ]
    by_cell = {point: [] for point in board}
    for index, shape in enumerate(shapes):
        for point in shape:
            by_cell[point].append(index)
    overlap_edges = set()
    for containing in by_cell.values():
        overlap_edges.update(combinations(containing, 2))
    controls = [
        ("empty", frozenset()),
        ("single_nw", frozenset([tile(0, 0, 0, 0)])),
        ("single_ne", frozenset([tile(0, 32, 1, 0)])),
        ("single_sw", frozenset([tile(32, 0, 0, 1)])),
        ("single_se", frozenset([tile(32, 32, 1, 1)])),
        ("explicit_asymmetric_disjoint_grid",
         frozenset(tile(3 * r, 3 * c, r % 2, c % 2)
                   for r in range(11) for c in range(11) if (r + 2 * c) % 5 != 0)),
    ]
    rows = []
    for name, function, index_action, source_permutation in specifications:
        assert image(function, board) == board
        assert image(function, cross) == cross
        for output_corner, input_corner in enumerate(source_permutation):
            assert image(function, corners[input_corner]) == corners[output_corner]
        vertex_action = []
        for original, params in zip(shapes, parameters):
            actual = image(function, original)
            expected = tile(*index_action(*params))
            assert actual == expected and actual in ids and len(actual) == 5
            vertex_action.append(ids[actual])
        assert len(set(vertex_action)) == 4356
        transported_edges = {tuple(sorted((vertex_action[a], vertex_action[b])))
                             for a, b in overlap_edges}
        assert transported_edges == overlap_edges
        packing_results = []
        for control_name, packing in controls:
            covered = frozenset().union(*packing)
            assert all(shape in ids for shape in packing)
            assert len(covered) == 5 * len(packing)
            holes = board - covered
            transformed = frozenset(image(function, shape) for shape in packing)
            transformed_cover = frozenset().union(*transformed)
            transformed_holes = board - transformed_cover
            assert all(shape in ids for shape in transformed)
            assert len(transformed) == len(packing)
            assert len(transformed_cover) == 5 * len(transformed)
            assert transformed_cover == image(function, covered)
            assert transformed_holes == image(function, holes)
            assert len(transformed_holes) == len(holes)
            old_budget = [len(corner & holes) for corner in corners]
            new_budget = [len(corner & transformed_holes) for corner in corners]
            assert new_budget == [old_budget[i] for i in source_permutation]
            assert len(cross & transformed_holes) == len(cross & holes)
            packing_results.append({"name": control_name, "tiles": len(packing),
                                    "holes": len(holes), "before_budget": old_budget,
                                    "after_budget": new_budget})
        rows.append({"transformation": name, "source_corner_permutation": source_permutation,
                     "all_4356_footprint_formulas_match": True,
                     "all_legal_tiles_bijectively_mapped": True,
                     "complete_overlap_graph_preserved": True,
                     "four_corner_regions_and_central_cross_match": True,
                     "packing_controls": packing_results})
    result = {"status": "FINITE_PHYSICAL_SYMMETRY_CONTROLS_PASSED_NOT_KERNEL_CHECKED",
              "checked_utc": datetime.now(timezone.utc).isoformat(),
              "source_sha256": digest(source), "source_bytes": source.stat().st_size,
              "geometry_sha256": digest(geometry), "statement_sha256": digest(statement),
              "audit_script_sha256": digest(Path(__file__)),
              "board_cells": len(board), "corner_order": ["NW", "NE", "SW", "SE"],
              "corner_cells_each": 289, "central_cross_cells": 69,
              "extended_point_control_count": len(extended_control),
              "extended_point_control_range": "0 <= row,column <= 70; finite control only",
              "legal_placements": len(shapes), "overlap_edges": len(overlap_edges),
              "total_distinct_tile_pairs": len(shapes) * (len(shapes) - 1) // 2,
              "transformations": rows, "solver_search_performed": False,
              "network_accessed": False, "lean_executed": False,
              "kernel_checked": False, "official_checked": False, "full_root_accepted": False,
              "scope": "Independent finite footprint, overlap-graph and explicit-packing controls; actual Lean proof elaboration and kernel acceptance remain outstanding."}
    (HERE / "finite-audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ["status", "source_sha256", "legal_placements", "overlap_edges", "total_distinct_tile_pairs", "kernel_checked"]}, indent=2))


if __name__ == "__main__":
    main()
