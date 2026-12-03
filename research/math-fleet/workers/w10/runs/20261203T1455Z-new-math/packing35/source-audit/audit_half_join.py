#!/usr/bin/env python3
"""Finite geometry audit of the exact two-half join; performs no SAT search."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess


BASE = Path(__file__).resolve().parent
SOURCE = BASE / "release-0937"
PIN = "495a5e2f373c278093b098f5fce14fea72b1bca0"
CONTROL_SHA = "8259999115d90040ca253ca2a0fdeaade3091bd7c897621bb557f01b802e23ff"
N = 35
BOARD = {(r, c) for r in range(N) for c in range(N)}
UPPER = {(r, c) for r in range(17) for c in range(N)}
LOWER = {(r, c) for r in range(18, N) for c in range(N)}


def cells(tile):
    """Independent bounding-box implementation, retaining all five cells."""
    r, c, a, b = tile
    assert 0 <= r <= 32 and 0 <= c <= 32 and a in (0, 2) and b in (0, 2)
    return frozenset(
        (r + i, c + j)
        for i in range(3)
        for j in range(3)
        if i == a or j == b
    )


def reflect_rows(tile):
    r, c, a, b = tile
    return (32 - r, c, 2 - a, b)


def reflect_columns(tile):
    r, c, a, b = tile
    return (r, 32 - c, a, 2 - b)


def mask(columns):
    return sum(1 << c for c in set(columns))


def columns(bits):
    return [c for c in range(N) if (bits >> c) & 1]


def occupied(tiles):
    return set().union(*(cells(tile) for tile in tiles)) if tiles else set()


def profile(name, tiles, side):
    required = UPPER if side == "upper" else LOWER
    tile_set = frozenset(tiles)
    assert len(tile_set) == len(tiles)
    used = set()
    for tile in tile_set:
        footprint = cells(tile)
        assert len(footprint) == 5 and footprint <= BOARD
        assert footprint & required
        assert used.isdisjoint(footprint), (name, tile)
        used.update(footprint)
    shared = frozenset(tile for tile in tile_set if tile[0] == 16)
    mid = mask(c for r, c in used if r == 17)
    shared_mid = mask(c for r, c in occupied(shared) if r == 17)
    assert shared_mid.bit_count() == len(shared)
    assert shared_mid & mid == shared_mid
    holes = sorted(required - used)
    result = {
        "name": name,
        "side": side,
        "tile_encoding": "(bounding_box_row, bounding_box_column, horizontal_arm_row_offset, vertical_arm_column_offset); offsets are 0 or 2",
        "tiles": sorted(tile_set),
        "tile_count": len(tile_set),
        "full_occupied_cell_count": len(used),
        "h": len(holes),
        "required_holes": holes,
        "S": sorted(shared),
        "S_count": len(shared),
        "S_horizontal_arm_row_counts": dict(sorted(Counter(str(tile[2] + 16) for tile in shared).items())),
        "S_middle_mask": shared_mid,
        "S_middle_columns": columns(shared_mid),
        "M": mid,
        "M_hex": f"0x{mid:09x}",
        "M_columns": columns(mid),
        "M_popcount": mid.bit_count(),
        "outside_required_cells": sorted(used - required),
        "physical_checks": {
            "all_tiles_legal": True,
            "all_full_footprints_disjoint": True,
            "every_selected_tile_meets_required_half": True,
            "S_equals_tiles_meeting_both_required_halves": shared == {tile for tile in tile_set if cells(tile) & UPPER and cells(tile) & LOWER},
        },
    }
    return result, tile_set, used, shared


def audit_pair(upper, lower):
    up, ut, uc, us = upper
    lo, lt, lc, ls = lower
    common_tiles = ut & lt
    assert common_tiles == us & ls
    common_cells = occupied(common_tiles)
    physical_intersection = uc & lc
    collisions = physical_intersection - common_cells
    intersection = up["M"] & lo["M"]
    union = up["M"] | lo["M"]
    same_s = us == ls
    mask_ok = intersection == up["S_middle_mask"] if same_s else False
    exact_join = same_s and mask_ok
    if same_s:
        assert exact_join == (not collisions)
    if exact_join:
        union_tiles = ut | lt
        assert len(occupied(union_tiles)) == 5 * len(union_tiles)
        assert len(BOARD - occupied(union_tiles)) == up["h"] + lo["h"] + 35 - union.bit_count()
    return {
        "upper": up["name"],
        "lower": lo["name"],
        "identical_S": same_s,
        "S_common": sorted(common_tiles),
        "S_only_in_upper": sorted(us - ls),
        "S_only_in_lower": sorted(ls - us),
        "middle_intersection_columns": columns(intersection),
        "middle_intersection_popcount": intersection.bit_count(),
        "middle_union_columns": columns(union),
        "middle_union_popcount": union.bit_count(),
        "middle_unoccupied_columns_of_set_union": columns(((1 << N) - 1) ^ union),
        "physical_intersection_cells": sorted(physical_intersection),
        "physical_collision_cells_after_deduplicating_common_tiles": sorted(collisions),
        "physical_collision_cell_count": len(collisions),
        "physical_collision_cells_by_row": dict(sorted(Counter(str(r) for r, c in collisions).items())),
        "union_is_legal_packing": not collisions,
        "exact_projection_join_compatible": exact_join,
        "failure_reasons": (["shared anchor-row-16 tile sets differ"] if not same_s else [])
        + (["middle-row intersection has more than 10 cells, whereas either shared tile set has only 10 tiles"] if intersection.bit_count() > len(us) else [])
        + (["distinct selected tiles overlap physically"] if collisions else []),
    }


def finite_geometry_checks():
    tiles = tuple(product(range(33), range(33), (0, 2), (0, 2)))
    footprints = {tile: cells(tile) for tile in tiles}
    assert len(tiles) == 4356
    assert len(set(footprints.values())) == len(tiles)
    for tile, footprint in footprints.items():
        r, c, a, b = tile
        direct_arms = {(r + a, c + k) for k in range(3)} | {(r + k, c + b) for k in range(3)}
        assert footprint == direct_arms and len(footprint) == 5 and footprint <= BOARD
        upper = bool(footprint & UPPER)
        lower = bool(footprint & LOWER)
        assert upper or lower
        assert upper == (r <= 16)
        assert lower == (r >= 16)
        assert (upper and lower) == (r == 16)
        assert cells(reflect_rows(tile)) == {(34 - x, y) for x, y in footprint}
        assert cells(reflect_columns(tile)) == {(x, 34 - y) for x, y in footprint}
        if r == 16:
            assert sum(x == 17 for x, y in footprint) == 1
    # Other U-only/L-only anchor pairs are separated by row bounds. The only
    # pair that can intersect has anchor rows 15 and 17 respectively.
    boundary_pairs = 0
    for u in tiles:
        if u[0] != 15:
            continue
        for l in tiles:
            if l[0] != 17:
                continue
            assert all(r == 17 for r, c in footprints[u] & footprints[l])
            boundary_pairs += 1
    assert boundary_pairs == 17424
    return {
        "legal_placements_checked": len(tiles),
        "unique_five_cell_footprints": True,
        "every_tile_meets_at_least_one_required_half": True,
        "shared_tiles_exactly_anchor_row16": True,
        "each_shared_tile_has_exactly_one_middle_row_cell": True,
        "both_reflection_coordinate_formulas_checked_on_all_tiles": True,
        "potentially_intersecting_U_only_L_only_pairs_checked": boundary_pairs,
        "all_such_intersections_lie_on_row17": True,
    }


def main():
    control_path = SOURCE / "prior-controls.json"
    raw = control_path.read_bytes()
    assert sha256(raw).hexdigest() == CONTROL_SHA
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=SOURCE, text=True).strip()
    assert revision == PIN
    witness = tuple(tuple(tile) for tile in json.loads(raw)["pair17-2-3-c0"]["tiles"])
    variants = {
        "upper_identity": profile("upper_identity", witness, "upper"),
        "upper_columns_reflected": profile("upper_columns_reflected", tuple(reflect_columns(t) for t in witness), "upper"),
        "lower_rows_reflected": profile("lower_rows_reflected", tuple(reflect_rows(t) for t in witness), "lower"),
        "lower_rows_and_columns_reflected": profile("lower_rows_and_columns_reflected", tuple(reflect_columns(reflect_rows(t)) for t in witness), "lower"),
    }
    assert all(p[0]["h"] == 5 and p[0]["tile_count"] == 126 and p[0]["S_count"] == 10 and p[0]["M_popcount"] == 24 for p in variants.values())
    pairings = [
        audit_pair(variants[u], variants[l])
        for u in ("upper_identity", "upper_columns_reflected")
        for l in ("lower_rows_reflected", "lower_rows_and_columns_reflected")
    ]
    assert len(pairings) == 4
    assert all(not p["exact_projection_join_compatible"] and not p["union_is_legal_packing"] for p in pairings)
    document = {
        "schema": "a214294-exact-half-join-geometry-audit-v1",
        "source": {
            "gist": "https://gist.github.com/lania980/856178980c492ca971b36582403e0028",
            "revision": revision,
            "file": "prior-controls.json",
            "file_sha256": CONTROL_SHA,
            "control_key": "pair17-2-3-c0",
        },
        "regions": {
            "upper_rows_half_open": [0, 17],
            "middle_row": 17,
            "lower_rows_half_open": [18, 35],
            "columns_half_open": [0, 35],
        },
        "mask_convention": "Bit c is the occupancy of global cell (17,c), c=0..34.",
        "scope": "Exact projections of a common full packing; each projection contains every selected tile meeting its required half and retains every selected tile's full five-cell footprint.",
        "join_rule": {
            "conditions": ["S_upper equals S_lower as global canonical tile sets", "M_upper bitwise-AND M_lower equals the middle-row mask of S"],
            "full_hole_count": "h_upper + h_lower + 35 - popcount(M_upper bitwise-OR M_lower)",
            "target": "15 full-board holes, equivalently 242 disjoint V pentominoes",
            "ordinary_proof_file": "HALF_JOIN_LEMMA.md",
        },
        "finite_geometry_checks": finite_geometry_checks(),
        "profiles": {name: p[0] for name, p in variants.items()},
        "four_reflected_pairings": pairings,
        "cardinality_obstruction_for_these_four_pairings": {
            "each_middle_mask_size": 24,
            "middle_row_width": 35,
            "intersection_size_lower_bound": 13,
            "required_intersection_size_if_shared_tiles_agreed": 10,
            "conclusion": "No two profiles from these upper/lower reflection variants are compatible.",
        },
        "known_upper_necessary_condition_for_any_15_hole_completion": {
            "fixed_upper_h": 5,
            "fixed_upper_middle_mask_size": 24,
            "fixed_shared_tile_count": 10,
            "lower_middle_mask_size_minus_lower_h": 11,
            "derivation": "15 = 5 + h_lower + 35 - (24 + popcount(M_lower) - 10)",
            "scope": "Necessary only after exact shared-tile and intersection compatibility; says nothing about existence.",
        },
        "no_solver_or_profile_enumeration_performed": True,
        "full_conjecture_solved": False,
    }
    target = BASE / "half-join-profiles.json"
    target.write_text(json.dumps(document, indent=2) + "\n")
    summary = {
        "schema": "a214294-exact-half-join-receipt-v1",
        "profiles_file": str(target),
        "profiles_sha256": sha256(target.read_bytes()).hexdigest(),
        "script_file": str(Path(__file__).resolve()),
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_revision": revision,
        "source_control_sha256": CONTROL_SHA,
        "geometry_checks": document["finite_geometry_checks"],
        "known_upper_summary": {k: variants["upper_identity"][0][k] for k in ("h", "tile_count", "S_count", "S", "S_middle_columns", "M", "M_hex", "M_columns", "M_popcount", "required_holes")},
        "pairing_summary": [{k: p[k] for k in ("upper", "lower", "identical_S", "S_common", "middle_intersection_popcount", "middle_union_popcount", "physical_collision_cell_count", "physical_collision_cells_by_row", "exact_projection_join_compatible")} for p in pairings],
        "no_solver_or_profile_enumeration_performed": True,
    }
    receipt = BASE / "half-join-receipt.json"
    receipt.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
