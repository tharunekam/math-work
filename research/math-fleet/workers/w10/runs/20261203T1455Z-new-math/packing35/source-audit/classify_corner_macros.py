"""Exact finite classification of the pinned 662 corner-hole patterns.

No solver, tiling search, or symmetry condition on a packing is used.
Indices refer to local-controls.json's unchanged zero-based record order.
"""
from collections import Counter
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "release-0937" / "local-controls.json"
SOURCE_PIN = "495a5e2f373c278093b098f5fce14fea72b1bca0"
CORES = {
    "P0": ((2, 3), (3, 0)),
    "P1": ((0, 3), (3, 2)),
    "P2": ((0, 0), (0, 2)),
    "P3": ((0, 0), (2, 0)),
}

def transpose(pattern):
    return tuple(sorted(64 * (x % 64) + x // 64 for x in pattern))

def coordinates(pattern):
    return [list(divmod(x, 64)) for x in pattern]

def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def classify():
    records = json.loads(SOURCE.read_bytes())
    patterns = [tuple(row[0]) for row in records]
    assert len(patterns) == 662 and len(set(patterns)) == 662
    assert all(tuple(sorted(p)) == p and len(p) in (2, 3) for p in patterns)
    lookup = {p: i for i, p in enumerate(patterns)}
    core_codes = {
        name: frozenset(64 * r + c for r, c in cells)
        for name, cells in CORES.items()
    }
    memberships = [
        [name for name, core in core_codes.items() if core <= set(pattern)]
        for pattern in patterns
    ]
    # No three-hole pattern contains two distinct complete two-hole cores.
    assert all(len(names) <= 1 for names in memberships)
    tmap = [lookup[transpose(p)] for p in patterns]
    assert all(tmap[tmap[i]] == i and tmap[i] != i for i in range(662))

    free = {i for i, names in enumerate(memberships) if not names}
    assert len(free) == 160 and all(len(patterns[i]) == 3 for i in free)
    selected = {
        "A": sorted(i for i, p in enumerate(patterns) if core_codes["P0"] <= set(p)),
        "B": sorted(i for i, p in enumerate(patterns) if core_codes["P2"] <= set(p)),
        "C": sorted(i for i in free if patterns[i] < transpose(patterns[i])),
    }
    assert [len(selected[x]) for x in ("A", "B", "C")] == [100, 151, 80]
    sets = {k: set(v) for k, v in selected.items()}
    assert not (sets["A"] & sets["B"] or sets["A"] & sets["C"] or sets["B"] & sets["C"])
    selected_all = set.union(*sets.values())
    assert len(selected_all) == 331
    maps = []
    for i, names in enumerate(memberships):
        if names == ["P0"]:
            group, representative = "A", i
        elif names == ["P1"]:
            group, representative = "A", tmap[i]
        elif names == ["P2"]:
            group, representative = "B", i
        elif names == ["P3"]:
            group, representative = "B", tmap[i]
        else:
            assert not names and i in free
            group = "C"
            representative = i if patterns[i] < transpose(patterns[i]) else tmap[i]
        assert representative in sets[group]
        transformed = i != representative
        assert (transpose(patterns[i]) if transformed else patterns[i]) == patterns[representative]
        maps.append({
            "pattern_index": i,
            "representative_index": representative,
            "transpose": transformed,
            "macro": group,
            "input_core": names[0] if names else None,
        })
    preimages = Counter(row["representative_index"] for row in maps)
    assert set(preimages) == selected_all and set(preimages.values()) == {2}
    assert all(maps[tmap[i]]["representative_index"] == maps[i]["representative_index"] for i in range(662))
    assert Counter(row["macro"] for row in maps) == {"A": 200, "B": 302, "C": 160}

    support_codes = sorted(set().union(*(set(patterns[i]) for i in free)))
    support = [divmod(x, 64) for x in support_codes]
    assert len(support) == 73
    assert {tuple(reversed(p)) for p in support} == set(support)
    assert all(r < 14 and c < 14 for r, c in support)
    assert all(r < 7 or c < 7 for r, c in support)
    assert all(max(r, c) <= 8 or min(r, c) <= 2 for r, c in support)
    assert all(max(r, c) <= 11 or min(r, c) == 0 for r, c in support)
    assert all(not (r >= 4 and c >= 8 or r >= 8 and c >= 4) for r, c in support)
    outside_codes = sorted(set(64 * r + c for r in range(17) for c in range(17)) - set(support_codes))
    sharp_14 = tuple(sorted(64 * r + c for r, c in ((0, 1), (0, 6), (0, 13))))
    sharp_10 = tuple(sorted(64 * r + c for r, c in ((2, 2), (2, 3), (6, 7))))
    assert lookup[sharp_14] in free and lookup[sharp_10] in free
    rows = {str(r): sorted(c for rr, c in support if rr == r)
            for r in sorted({r for r, c in support})}

    return {
        "schema": "a214294-corner-macrofamilies-v1",
        "source_revision": SOURCE_PIN,
        "source_file": str(SOURCE),
        "source_sha256": sha256(SOURCE),
        "catalog_order": "The unchanged record order of local-controls.json; each hole list is sorted.",
        "pattern_index_base": 0,
        "coordinate_order": ["row", "column"],
        "coordinate_encoding": "64*row+column",
        "catalog_patterns": 662,
        "selected_representatives": 331,
        "representative_normalization": "P0 for the P0/P1 pair, P2 for the P2/P3 pair, lexicographically smaller encoded hole tuple for core-free transpose pairs.",
        "cores": {
            name: {
                "coordinates": [list(p) for p in pts],
                "catalog_pattern_index": lookup[tuple(sorted(core_codes[name]))],
                "two_hole_filtered_index": [i for i, p in enumerate(patterns) if len(p) == 2].index(lookup[tuple(sorted(core_codes[name]))]),
            }
            for name, pts in CORES.items()
        },
        "macros": {
            "A": {
                "meaning": "After normalization the NW hole set contains P0={(2,3),(3,0)}.",
                "representative_count": 100,
                "input_count": 200,
                "two_hole_representatives": 1,
                "three_hole_representatives": 99,
                "representative_indices": selected["A"],
                "forced_hole_coordinates": [[2, 3], [3, 0]],
            },
            "B": {
                "meaning": "After normalization the NW hole set contains P2={(0,0),(0,2)}.",
                "representative_count": 151,
                "input_count": 302,
                "two_hole_representatives": 1,
                "three_hole_representatives": 150,
                "representative_indices": selected["B"],
                "forced_hole_coordinates": [[0, 0], [0, 2]],
            },
            "C": {
                "meaning": "NW has exactly3 holes and contains none of the four two-hole cores; all holes belong to the73-cell support.",
                "representative_count": 80,
                "input_count": 160,
                "two_hole_representatives": 0,
                "three_hole_representatives": 80,
                "representative_indices": selected["C"],
                "allowed_hole_codes": support_codes,
                "allowed_hole_coordinates": [list(p) for p in support],
                "allowed_hole_columns_by_row": rows,
                "forced_covered_codes": outside_codes,
                "forced_covered_cell_count": len(outside_codes),
                "simple_necessary_regions": [
                    "All holes lie in[0,14)x[0,14).",
                    "Every cell of[7,17)x[7,17) is covered.",
                    "Every cell of[4,17)x[8,17) and[8,17)x[4,17) is covered.",
                    "A hole outside[0,9)x[0,9) has row<=2 or column<=2.",
                    "A hole with max(row,column)>=12 lies on row0 or column0.",
                ],
                "sharp_14_square_witness_pattern_index": lookup[sharp_14],
                "sharp_inner10_square_witness_pattern_index": lookup[sharp_10],
            },
        },
        "all_representative_indices": sorted(selected_all),
        "all_representative_indices_macro_order": selected["A"] + selected["B"] + selected["C"],
        "transpose_index_by_input": tmap,
        "normalization_by_input": maps,
        "finite_checks": {
            "no_pattern_contains_two_distinct_cores": True,
            "no_transpose_fixed_patterns": True,
            "catalog_transpose_closed": True,
            "macros_disjoint": True,
            "normalization_covers_all662": True,
            "each_representative_has_exactly2_inputs": True,
            "representative_count331": True,
            "support73_is_transpose_invariant": True,
        },
        "scope": "Complete finite classification of the computationally certified local catalog. Rotation/transpose normalize a packing; no packing symmetry is imposed. This is not a full-board impossibility proof or a Lean-kernel certificate.",
        "dependency_receipt": "catalog-replay-receipt.json",
    }

if __name__ == "__main__":
    data = classify()
    target = ROOT / "corner-macrofamilies.json"
    target.write_text(json.dumps(data, indent=2) + "\n")
    receipt = {
        "schema": "a214294-corner-macrofamilies-check-v1",
        "source_revision": SOURCE_PIN,
        "source_sha256": sha256(SOURCE),
        "script_sha256": sha256(__file__),
        "output": str(target),
        "output_sha256": sha256(target),
        "finite_checks": data["finite_checks"],
        "representatives": {k: v["representative_count"] for k, v in data["macros"].items()},
        "catalog_inputs": {k: v["input_count"] for k, v in data["macros"].items()},
        "exception_support_cells": 73,
        "exception_forced_covered_cells": 216,
        "no_solver_invoked": True,
    }
    (ROOT / "corner-macrofamilies-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))
