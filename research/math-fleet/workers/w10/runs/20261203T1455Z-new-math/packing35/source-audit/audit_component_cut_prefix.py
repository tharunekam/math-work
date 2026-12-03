#!/usr/bin/env python3
"""Replay a fixed complete-line prefix of the lazy cut log, without SAT."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import time

import audit_interface_component_cuts as geometry

BASE = Path(__file__).resolve().parent
DEFAULT_LOG = Path("/tmp/w10-180210011b6a-packing/strategy/lazy-interface/cuts.jsonl")


def point_mask(points):
    return sum(1 << (35 * r + c) for r, c in set(points))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--log", type=Path, default=DEFAULT_LOG)
    parser.add_argument("--prefix-bytes", type=int)
    args = parser.parse_args()
    begin = time.monotonic()
    # One bounded read captures a snapshot even while the producer appends.
    with args.log.open("rb") as stream:
        raw = stream.read(args.prefix_bytes) if args.prefix_bytes is not None else stream.read()
    if args.prefix_bytes is not None:
        assert len(raw) == args.prefix_bytes and raw.endswith(b"\n")
    else:
        raw = raw[:raw.rfind(b"\n") + 1]
    assert raw
    prefix_hash = sha256(raw).hexdigest()
    lines = raw.splitlines()

    model = geometry.interface_model.build()
    digest = sha256(f"p cnf {model['variables']} {len(model['clauses'])}\n".encode())
    for clause in model["clauses"]:
        digest.update((" ".join(map(str, clause)) + " 0\n").encode())
    assert digest.hexdigest() == geometry.EXPECTED_BASE
    catalog_path = BASE / "release-0937/local-controls.json"
    catalog_raw = catalog_path.read_bytes()
    catalog = json.loads(catalog_raw)
    triples = [(i, row[0]) for i, row in enumerate(catalog) if len(row[0]) == 3]
    assert len(triples) == 658
    patterns = {}
    for q in range(4):
        rows = []
        for current, (index, pattern) in zip(model["flags"][q], triples):
            points = geometry.pattern_cells(q, pattern)
            assert current["catalog_index"] == index
            assert set(map(tuple, current["holes"])) == points
            rows.append({"index": index, "flag": current["flag"], "points": points, "mask": point_mask(points)})
        patterns[q] = rows
    pattern_lookup = {(q, row["index"]): row for q, rows in patterns.items() for row in rows}
    cross_hole_lookup = {v: p for p, v in model["cross_holes"].items()}
    interface_footprints = {i: geometry.cells(t) for i, t in enumerate(model["tiles"], 1)}
    full_footprints = [geometry.cells(t) for t in geometry.PLACEMENTS]
    full_masks = [point_mask(points) for points in full_footprints]
    full_by_cell = defaultdict(set)
    for i, points in enumerate(full_footprints):
        assert len(points) == 5 and points <= geometry.BOARD
        assert len(geometry.components(points)) == 1
        assert geometry.score(points) == (0, 0, 0, 0)
        for p in points:
            full_by_cell[p].add(i)
    point_scores = {p: geometry.score({p}) for p in geometry.BOARD}

    counts = Counter()
    kinds = Counter()
    quadrants = Counter()
    candidates = set()
    clause_lengths = []
    seen_clauses = set()
    last_candidate = 0
    for line_number, line in enumerate(lines, 1):
        cut = json.loads(line)
        assert cut["cut_index"] == line_number
        assert cut["candidate"] >= last_candidate >= 0
        last_candidate = cut["candidate"]
        candidates.add(last_candidate)
        kind, q = cut["kind"], cut["quadrant"]
        assert kind in ("fixed-pattern-separator", "all-catalog-separator") and q in range(4)
        kinds[kind] += 1
        quadrants[q] += 1
        region = frozenset(map(tuple, cut["component_cells"]))
        assert len(region) == len(cut["component_cells"]) > 0
        assert region <= geometry.QUADS[q] and len(geometry.components(region)) == 1
        region_mask = point_mask(region)
        region_score = geometry.score(region)
        assert cut["area"] == len(region) and tuple(cut["signed_score"]) == region_score
        assert len(region) % 5 or region_score != (0, 0, 0, 0)
        counts["area_obstructions"] += bool(len(region) % 5)
        counts["score_obstructions"] += region_score != (0, 0, 0, 0)
        counts["score_only_obstructions"] += len(region) % 5 == 0
        selected = pattern_lookup[q, cut["selected_catalog_index"]]
        assert not selected["points"] & region

        tile_ids = cut["tile_blockers"]
        cross_ids = cut["cross_hole_blockers"]
        assert tile_ids == sorted(set(tile_ids)) and cross_ids == sorted(set(cross_ids))
        fixed_tiles = set()
        for tile_id in tile_ids:
            footprint = interface_footprints[tile_id]
            assert footprint.isdisjoint(region) and footprint.isdisjoint(fixed_tiles)
            fixed_tiles.update(footprint)
        fixed_holes = {cross_hole_lookup[v] for v in cross_ids}
        assert len(fixed_holes) == len(cross_ids) <= 3
        assert fixed_holes.isdisjoint(fixed_tiles)
        assert selected["points"].isdisjoint(fixed_tiles)
        boundary = (geometry.neighbors(region) & geometry.BOARD) - region
        pattern_boundary = boundary & selected["points"]
        assert sorted(pattern_boundary) == list(map(tuple, cut["pattern_boundary_holes"]))
        for tile_id in tile_ids:
            assert interface_footprints[tile_id] & boundary
        assert fixed_holes <= boundary
        blockers = fixed_tiles | fixed_holes
        if kind == "fixed-pattern-separator":
            assert pattern_boundary
            assert cut["catalog_alternatives_checked"] == 0
            assert cut["admissible_catalog_indices"] == []
            blockers |= pattern_boundary
            expected_clause = [-selected["flag"]]
            counts["fixed_patterns_excluded"] += 1
        else:
            assert not pattern_boundary
            assert cut["catalog_alternatives_checked"] == 658
            admissible_indices, admissible_flags = [], []
            for alternative in patterns[q]:
                removed_mask = region_mask & alternative["mask"]
                residual_area = len(region) - removed_mask.bit_count()
                removed_score = [0, 0, 0, 0]
                for p in alternative["points"]:
                    if p in region:
                        removed_score = [x + y for x, y in zip(removed_score, point_scores[p])]
                residual_score = tuple(x - y for x, y in zip(region_score, removed_score))
                area_ok, score_ok = residual_area % 5 == 0, residual_score == (0, 0, 0, 0)
                counts["alternative_patterns_checked"] += 1
                if area_ok and score_ok:
                    admissible_indices.append(alternative["index"])
                    admissible_flags.append(alternative["flag"])
                else:
                    counts["alternative_patterns_excluded"] += 1
                    counts["alternatives_excluded_by_area"] += not area_ok
                    counts["alternatives_excluded_by_score"] += not score_ok
            assert cut["admissible_catalog_indices"] == admissible_indices
            assert selected["index"] not in admissible_indices
            expected_clause = admissible_flags
            counts["empty_admissible_pattern_sets"] += not admissible_flags
            counts["admissible_patterns_retained"] += len(admissible_flags)

        # The complete board boundary, rather than a quadrant-clipped boundary,
        # is the essential premise. Enumerate every legal crossing tile as well.
        assert boundary <= blockers
        blocker_mask = point_mask(blockers)
        touching = set().union(*(full_by_cell[p] for p in region))
        for tile_index in touching:
            footprint_mask = full_masks[tile_index]
            if footprint_mask & ~region_mask:
                counts["crossing_tile_checks"] += 1
                assert footprint_mask & blocker_mask
        counts["boundary_cells_checked"] += len(boundary)
        counts["boundary_cross_cells_checked"] += len(boundary & geometry.CROSS)
        expected_clause += [-i for i in tile_ids] + [-i for i in cross_ids]
        assert expected_clause == cut["clause"]
        assert len(set(expected_clause)) == len(expected_clause)
        assert not set(expected_clause) & {-x for x in expected_clause}
        clause_key = tuple(sorted(expected_clause))
        assert clause_key not in seen_clauses
        seen_clauses.add(clause_key)
        clause_lengths.append(len(expected_clause))
        # A full extension falsifying this clause fixes all recorded blockers
        # and an excluded exact pattern. Closure then contradicts area/score.
        counts["clauses_with_independent_full_extension_proof"] += 1

    with args.log.open("rb") as stream:
        current_prefix = stream.read(len(raw))
    assert current_prefix == raw, "Cut log was replaced or edited during audit."
    source_files = {
        "interface_model": geometry.STRATEGY / "interface_model.py",
        "signed_model": geometry.STRATEGY / "signed_model.py",
        "lazy_interface": geometry.STRATEGY / "lazy_interface.py",
        "audit_static_geometry": Path(geometry.__file__),
        "audit_prefix": Path(__file__).resolve(),
    }
    receipt = {
        "schema": "a214294-lazy-component-cut-prefix-audit-v1",
        "judgment": "PASS: every clause in the identified log prefix is independently justified by closed-boundary geometry and the exact C3333X3 catalog semantics",
        "cut_log": str(args.log),
        "prefix_bytes": len(raw),
        "prefix_complete_lines": len(lines),
        "prefix_sha256": prefix_hash,
        "prefix_still_identical_after_audit": True,
        "first_cut_index": 1,
        "last_cut_index": len(lines),
        "represented_candidate_count": len(candidates),
        "last_candidate": last_candidate,
        "base_cnf_sha256": geometry.EXPECTED_BASE,
        "catalog_sha256": sha256(catalog_raw).hexdigest(),
        "source_sha256": {name: sha256(path.read_bytes()).hexdigest() for name, path in source_files.items()},
        "cut_kinds": dict(kinds),
        "cuts_by_quadrant": dict(sorted(quadrants.items())),
        "counts": dict(counts),
        "minimum_clause_length": min(clause_lengths),
        "maximum_clause_length": max(clause_lengths),
        "all_4356_legal_tiles_connected_and_zero_score": True,
        "all_future_tiles_crossing_each_component_boundary_hit_fixed_blockers": True,
        "all_excluded_patterns_fail_necessary_area_or_score": True,
        "every_literal_matches_the_pinned_interface_variable_map": True,
        "all_clauses_unique_in_prefix": True,
        "geometric_proof": str(BASE / "COMPONENT_CUTS_AUDIT.md"),
        "scope": "Necessary conditions for full C3333X3 extensions only. This does not assert UNSAT, tilability of any survivor, or correctness of later log suffixes.",
        "elapsed_seconds": time.monotonic() - begin,
        "no_solver_calls": True,
        "no_shared_source_or_log_writes": True,
        "no_Lean_kernel_check": True,
    }
    destination = BASE / "component-cut-audit"
    destination.mkdir(exist_ok=True)
    output = destination / f"prefix-{len(lines):06d}-{prefix_hash[:12]}-receipt.json"
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"receipt": str(output), **receipt}, indent=2))


if __name__ == "__main__":
    main()
