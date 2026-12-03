"""All-budget interface relaxation of the ordinary 35-by-35 V-packing problem.

The first 756 variables are exactly interface_model's full-footprint interface
tiles. Every board cell has an explicit genuine-hole variable. A remaining
uncovered, non-hole quadrant cell is intended for an omitted internal tile.
Imports and build() perform no solver calls and write no files.

build(total_holes=15, normalize_small_corner=True, prior_bounds=True)
returns deterministic maps, exact truncated hole thresholds, and CNF clauses.
Twenty-hole positive controls use normalize_small_corner=False.
"""

from __future__ import annotations

from collections import defaultdict
from hashlib import sha256
from itertools import combinations

import signed_model as m
from interface_model import Totalizer
from frame_cuts import append_frame_cuts


def cnf_hash(model):
    digest = sha256(f"p cnf {model['variables']} {len(model['clauses'])}\n".encode())
    for clause in model["clauses"]:
        digest.update((" ".join(map(str, clause)) + " 0\n").encode())
    return digest.hexdigest()


def build(total_holes=15, normalize_small_corner=True, prior_bounds=True):
    """Build a necessary full-packing relaxation with an exact total hole count.

    quadrant_count_bits[q][k] means q has at least k+1 holes, for every stored
    threshold. Every unary counter is truncated at total_holes+1. The optional
    NW<=3 normalization is exhaustive only for total_holes<=15, and is rejected
    for larger totals. prior_bounds=False also omits the prior-dependent frame
    cuts. Conditional complete corner catalogs remain present in both modes.
    """
    if type(total_holes) is not int or not 4 <= total_holes <= 1225:
        raise ValueError("total_holes must be an integer from 4 through 1225")
    if normalize_small_corner and total_holes > 15:
        raise ValueError("NW<=3 is not an exhaustive normalization above 15 holes; disable it")
    tiles = [t for t in m.baseline.PYRAMIDS if m.baseline.cells(t) & m.CROSS]
    assert len(tiles) == 756
    by_cell = defaultdict(list)
    for variable, tile in enumerate(tiles, 1):
        for point in m.baseline.cells(tile):
            by_cell[point].append(variable)
    assert len(by_cell) == 325
    number = len(tiles)
    holes = {}
    for point in sorted(m.BOARD):
        number += 1
        holes[point] = number
    assert min(holes.values()) == 757 and max(holes.values()) == 1981
    covered = {}
    for point in sorted(by_cell):
        number += 1
        covered[point] = number
    assert min(covered.values()) == 1982 and max(covered.values()) == 2306

    clauses = []
    for point, choices in sorted(by_cell.items()):
        # All collision constraints retain the full five-cell footprints.
        clauses.extend([-a, -b] for a, b in combinations(choices, 2))
        clauses.extend([-tile, covered[point]] for tile in choices)
        clauses.append([-covered[point]] + choices)
        clauses.append([-holes[point], -covered[point]])
        if point in m.CROSS:
            # No omitted interior tile can reach a cross cell.
            clauses.append([covered[point], holes[point]])
    footprint_clause_count = len(clauses)

    unary = Totalizer(number, clauses, cap=total_holes + 1)
    quadrant_bits = [unary.count([holes[p] for p in sorted(q)]) for q in m.QUADS]
    cross_bits = unary.count([holes[p] for p in sorted(m.CROSS)])
    north_bits = unary.merge(quadrant_bits[0], quadrant_bits[1])
    south_bits = unary.merge(quadrant_bits[2], quadrant_bits[3])
    all_quadrant_bits = unary.merge(north_bits, south_bits)
    total_bits = unary.merge(all_quadrant_bits, cross_bits)
    clauses.append([total_bits[total_holes - 1]])
    if total_holes < len(total_bits):
        clauses.append([-total_bits[total_holes]])
    if prior_bounds:
        clauses.extend([[bits[1]] for bits in quadrant_bits])
        clauses.extend([[quadrant_bits[a][2], quadrant_bits[b][2]]
                        for a, b in ((0, 1), (0, 2), (1, 3), (2, 3))])
        if total_holes < 12:
            clauses.append([])
        else:
            clauses.append([all_quadrant_bits[11]])
            cross_cap = total_holes - 12
            if cross_cap < len(cross_bits):
                clauses.append([-cross_bits[cross_cap]])
    if normalize_small_corner:
        clauses.append([-quadrant_bits[0][3]])
    count_clause_count = len(clauses) - footprint_clause_count

    # Each flag describes exactly its complete 2- or 3-hole set. Distinct flags
    # cannot both hold: listed holes plus the cardinality upper bound disagree.
    # If the count is >=4 every flag is false; otherwise completeness supplies
    # the unique matching flag. No choice between different actual holes is
    # hidden in the selector semantics.
    number = unary.n
    catalog = m.patterns()
    assert len(catalog) == 662 and {len(p) for p in catalog} == {2, 3}
    flags = []
    for q in range(4):
        rows = []
        support = {p: [] for p in m.QUADS[q]}
        for index, pattern in enumerate(catalog):
            number += 1
            flag = number
            points = frozenset(m.local(q, code) for code in pattern)
            assert len(points) == len(pattern) and points <= m.QUADS[q]
            rows.append({"flag": flag, "catalog_index": index,
                         "holes": sorted(points), "hole_count": len(points), "score": m.score(points)})
            for point in sorted(points):
                clauses.append([-flag, holes[point]])
                support[point].append(flag)
            clauses.append([-flag, -quadrant_bits[q][len(points)]])
        clauses.append([quadrant_bits[q][3]] + [row["flag"] for row in rows])
        for point in sorted(support):
            clauses.append([quadrant_bits[q][3], -holes[point]] + support[point])
        flags.append(rows)
    catalog_clause_count = len(clauses) - footprint_clause_count - count_clause_count

    binary = m.CounterCNF(number, clauses)
    area_bits = []
    area_clause_count = 0
    score_clause_count = 0
    for q in range(4):
        region = sorted(m.QUADS[q])
        interface_points = sorted(m.QUADS[q] & set(covered))
        assert len(region) == 289 and len(interface_points) == 64
        area_literals = [holes[p] for p in region] + [covered[p] for p in interface_points]
        before = len(clauses)
        bits = binary.sum_bits(area_literals)
        area_bits.append(bits)
        for value in range(1 << len(bits)):
            if value % 5 == 289 % 5:
                continue
            if any(bit is None and (value >> i) & 1 for i, bit in enumerate(bits)):
                continue
            clauses.append([-bit if (value >> i) & 1 else bit
                            for i, bit in enumerate(bits) if bit is not None])
        area_clause_count += len(clauses) - before
        before = len(clauses)
        for axis in range(4):
            positive, negative = [], []
            for point in region:
                weight = m.cell_score(*point)[axis]
                if weight == 1:
                    positive.append(holes[point])
                elif weight == -1:
                    negative.append(-holes[point])
            for point in interface_points:
                weight = m.cell_score(*point)[axis]
                if weight == 1:
                    positive.append(covered[point])
                elif weight == -1:
                    negative.append(-covered[point])
            # Sum positive terms minus negative terms equals 1.
            binary.exact_sum(positive + negative, 1 + len(negative))
        score_clause_count += len(clauses) - before

    frame_count = append_frame_cuts(clauses, quadrant_bits, tiles) if prior_bounds else 0
    model = {
        "tiles": tiles,
        "holes": holes,
        "covered": covered,
        "cross_holes": {p: holes[p] for p in sorted(m.CROSS)},
        "flags": flags,
        "quadrant_count_bits": quadrant_bits,
        "cross_count_bits": cross_bits,
        "all_quadrant_count_bits": all_quadrant_bits,
        "total_count_bits": total_bits,
        "area_bits": area_bits,
        "variables": binary.n,
        "clauses": clauses,
        "total_holes": total_holes,
        "normalize_small_corner": bool(normalize_small_corner),
        "prior_bounds": bool(prior_bounds),
        "metadata": {
            "schema": "a214294-general-interface-v1",
            "tile_variables": 756,
            "hole_variables": 1225,
            "covered_variables": 325,
            "catalog_flags": 4 * 662,
            "unary_counter_cap": total_holes + 1,
            "footprint_clauses": footprint_clause_count,
            "hole_count_and_prior_clauses": count_clause_count,
            "conditional_catalog_clauses": catalog_clause_count,
            "quadrant_area_clauses": area_clause_count,
            "quadrant_signed_score_clauses": score_clause_count,
            "frame_clauses": frame_count,
            "prior_dependencies": (["corner9-proof", "depth12-proof", "A0-proof", "A2-proof", "B-proof"]
                                   if prior_bounds else []),
            "catalog_dependency": "catalog-proof, complete 4 two-hole and 658 three-hole patterns",
            "normalization": "NW has at most three holes" if normalize_small_corner else "none",
            "scope": "Necessary interface relaxation for full ordinary-board packings with the specified exact hole count; interior tilings remain omitted.",
        },
    }
    assert sum(model["metadata"][key] for key in (
        "footprint_clauses", "hole_count_and_prior_clauses", "conditional_catalog_clauses",
        "quadrant_area_clauses", "quadrant_signed_score_clauses", "frame_clauses")) == len(clauses)
    assert all(all(type(lit) is int and 0 < abs(lit) <= binary.n for lit in clause) for clause in clauses)
    return model


def exact_assumptions(model, selected_tiles, hole_cells):
    """Fix every semantic variable from explicit physical tiles and hole cells.

    selected_tiles contains only the interface placements. The hole set must
    describe the entire board, including omitted interiors. All auxiliary
    counters remain unassigned for a solver/circuit checker to verify.
    """
    chosen = {tuple(tile) for tile in selected_tiles}
    tile_set = set(model["tiles"])
    if not chosen <= tile_set:
        raise ValueError("An assumed selected tile is absent from the interface")
    holes = frozenset(tuple(p) for p in hole_cells)
    if not holes <= m.BOARD:
        raise ValueError("A hole lies outside the board")
    used = set()
    for tile in chosen:
        points = m.baseline.cells(tile)
        if points & used:
            raise ValueError("Assumed interface tiles physically overlap")
        used.update(points)
    if holes & used:
        raise ValueError("An assumed hole overlaps an interface tile")
    assumptions = [v if tile in chosen else -v for v, tile in enumerate(model["tiles"], 1)]
    assumptions.extend(v if p in holes else -v for p, v in model["holes"].items())
    assumptions.extend(v if p in used else -v for p, v in model["covered"].items())
    for q, rows in enumerate(model["flags"]):
        actual = holes & m.QUADS[q]
        for row in rows:
            flag = row["flag"]
            assumptions.append(flag if actual == frozenset(map(tuple, row["holes"])) else -flag)
    assert len({abs(v) for v in assumptions}) == len(assumptions) == 4954
    return assumptions


def verify(model, assignment):
    """Check every CNF clause and the corresponding physical interface witness."""
    if isinstance(assignment, str):
        literals = [int(v) for line in assignment.splitlines() if line.startswith("v ") for v in line[2:].split() if int(v)]
    else:
        literals = list(assignment)
    true = {lit for lit in literals if lit > 0}
    assert all(any((lit > 0) == (abs(lit) in true) for lit in clause) for clause in model["clauses"])
    chosen = [tile for v, tile in enumerate(model["tiles"], 1) if v in true]
    used = set()
    for tile in chosen:
        points = m.baseline.cells(tile)
        assert len(points) == 5 and points <= m.BOARD and points & m.CROSS
        assert used.isdisjoint(points)
        used.update(points)
    holes = {p for p, v in model["holes"].items() if v in true}
    assert len(holes) == model["total_holes"] and holes.isdisjoint(used)
    assert holes & m.CROSS == m.CROSS - used
    for p, v in model["covered"].items():
        assert (v in true) == (p in used)
    quadrants = []
    for q, region in enumerate(m.QUADS):
        qholes = holes & region
        qcovered = used & region
        assert (len(qholes) + len(qcovered)) % 5 == 289 % 5
        assert m.add(m.score(qholes), m.score(qcovered)) == (1, 1, 1, 1)
        for k, bit in enumerate(model["quadrant_count_bits"][q], 1):
            assert (bit in true) == (len(qholes) >= k)
        selected = [row for row in model["flags"][q] if row["flag"] in true]
        if len(qholes) <= 3:
            assert len(selected) == 1 and set(map(tuple, selected[0]["holes"])) == qholes
        else:
            assert not selected
        quadrants.append({"quadrant": q, "hole_count": len(qholes), "holes": sorted(qholes),
                          "catalog_index": selected[0]["catalog_index"] if selected else None,
                          "interface_covered": len(qcovered), "interface_score": m.score(qcovered),
                          "hole_score": m.score(qholes),
                          "unfilled_interior_cells": len(region - used - holes)})
    cross_count = len(holes & m.CROSS)
    for k, bit in enumerate(model["cross_count_bits"], 1):
        assert (bit in true) == (cross_count >= k)
    for k, bit in enumerate(model["total_count_bits"], 1):
        assert (bit in true) == (len(holes) >= k)
    if model["normalize_small_corner"]:
        assert quadrants[0]["hole_count"] <= 3
    if model["prior_bounds"]:
        counts = [row["hole_count"] for row in quadrants]
        assert min(counts) >= 2 and sum(counts) >= 12
        assert all(counts[a] + counts[b] >= 5 for a, b in ((0, 1), (0, 2), (1, 3), (2, 3)))
        assert cross_count <= model["total_holes"] - 12
    return {"verified": True, "interface_tile_count": len(chosen), "tiles": chosen,
            "hole_count": len(holes), "holes": sorted(holes), "proposed_full_board_holes": sorted(holes),
            "cross_holes": sorted(holes & m.CROSS), "quadrants": quadrants,
            "uncovered_cells_not_designated_holes": len(m.BOARD - used - holes),
            "scope": "Verified interface relaxation only; omitted quadrant interiors still require actual tilings."}
