#!/usr/bin/env python3
"""Independent centered-matrix audit of semantic D4 clause transport. No SAT."""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "strategy"))
import interface_model
import interface_symmetry

MATRICES = {
    "identity": ((1, 0), (0, 1)),
    "rot90": ((0, 1), (-1, 0)),
    "rot180": ((-1, 0), (0, -1)),
    "rot270": ((0, -1), (1, 0)),
    "reflect_rows": ((-1, 0), (0, 1)),
    "reflect_columns": ((1, 0), (0, -1)),
    "transpose": ((0, 1), (1, 0)),
    "anti_transpose": ((0, -1), (-1, 0)),
}
PREFIX_BYTES = 2342611
PREFIX_SHA = "8fd7735e2ca1b691ea5e74c03d829d6060c2b8d33eb11c0224f52bff593220c3"
BASE_SHA = "b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de"


def reference_point(p, g):
    x, y = p[0] - 17, p[1] - 17
    a, b = MATRICES[g]
    return 17 + a[0] * x + a[1] * y, 17 + b[0] * x + b[1] * y


def reference_cells(t):
    r, c, a, b = t
    return frozenset({(r + a, c + k) for k in range(3)} | {(r + k, c + b) for k in range(3)})


def multiply(a, b):
    return tuple(tuple(sum(a[r][k] * b[k][c] for k in range(2)) for c in range(2)) for r in range(2))


def main():
    model = interface_model.build()
    digest = sha256(f"p cnf {model['variables']} {len(model['clauses'])}\n".encode())
    for clause in model["clauses"]:
        digest.update((" ".join(map(str, clause)) + " 0\n").encode())
    assert digest.hexdigest() == BASE_SHA
    transport = interface_symmetry.SymmetryTransport(model)
    assert set(transport.transform_ids) == set(MATRICES)
    board = frozenset(product(range(35), repeat=2))
    cross = frozenset(p for p in board if p[0] == 17 or p[1] == 17)
    quadrants = tuple(frozenset((r, c) for r, c in board if r != 17 and c != 17
                               and (r >= 18) == (q >= 2) and (c >= 18) == bool(q % 2)) for q in range(4))
    target_quad = {points: q for q, points in enumerate(quadrants)}
    footprint_to_id = {reference_cells(t): v for v, t in enumerate(model["tiles"], 1)}
    pattern_to_id = {(q, frozenset(map(tuple, row["holes"]))): row["flag"]
                     for q, rows in enumerate(model["flags"]) for row in rows}
    flag_to_q = {row["flag"]: q for q, rows in enumerate(model["flags"]) for row in rows}
    ref_maps = {}
    checks = Counter()
    legal_full_footprints = {reference_cells(t) for t in product(range(33), range(33), (0, 2), (0, 2))}
    assert len(legal_full_footprints) == 4356
    for g in MATRICES:
        point_map = {p: reference_point(p, g) for p in board}
        assert set(point_map.values()) == board
        for p in board:
            assert transport.map_point(p, g) == point_map[p]
            checks["independent_point_images"] += 1
        for footprint in legal_full_footprints:
            assert frozenset(point_map[p] for p in footprint) in legal_full_footprints
            checks["full_tile_images"] += 1
        quad_map = [target_quad[frozenset(point_map[p] for p in quad)] for quad in quadrants]
        assert list(transport.quadrant_maps[g]) == quad_map
        ref = {}
        for v, tile in enumerate(model["tiles"], 1):
            ref[v] = footprint_to_id[frozenset(point_map[p] for p in reference_cells(tile))]
        for q, rows in enumerate(model["flags"]):
            for row in rows:
                holes = frozenset(point_map[tuple(p)] for p in row["holes"])
                ref[row["flag"]] = pattern_to_id[quad_map[q], holes]
                checks["independent_catalog_images"] += 1
        for point, variable in model["cross_holes"].items():
            ref[variable] = model["cross_holes"][point_map[point]]
        assert ref == dict(transport.variable_maps[g])
        assert set(ref) == set(ref.values()) == transport.allowed_variables
        ref_maps[g] = ref
        for v, image in ref.items():
            for sign in (-1, 1):
                assert transport.map_literal(sign * v, g) == sign * image
                checks["signed_literal_images"] += 1
                inverse = transport.inverse_transform_ids[g]
                assert transport.map_literal(sign * image, inverse) == sign * v
                checks["signed_inverse_roundtrips"] += 1

    matrix_to_id = {m: g for g, m in MATRICES.items()}
    for outer, inner in product(MATRICES, repeat=2):
        composed = matrix_to_id[multiply(MATRICES[outer], MATRICES[inner])]
        assert transport.composition[outer][inner] == composed
        for v in transport.allowed_variables:
            assert ref_maps[outer][ref_maps[inner][v]] == ref_maps[composed][v]
            checks["independent_semantic_composition_images"] += 1

    def audit_orbit(clause):
        untouched = list(clause)
        expected = {}
        for g in transport.transform_ids:
            image = tuple(sorted({ref_maps[g][abs(lit)] * (1 if lit > 0 else -1) for lit in clause}))
            expected.setdefault(image, []).append(g)
        records = transport.orbit(clause)
        assert {tuple(r["clause"]): r["transform_ids"] for r in records} == expected
        assert clause == untouched
        assert len(records) in (1, 2, 4, 8)
        checks["clause_orbits"] += 1
        checks["nominal_transformed_clauses"] += 8
        checks["distinct_images_within_orbits"] += len(records)
        return records

    # Exercise normalization, empty clauses, all signs and all semantic sorts.
    some_flag = model["flags"][0][0]["flag"]
    some_cross = model["cross_holes"][(17, 0)]
    for clause in ([], [1, 1], [1, -1], [1, -2, some_flag, -some_cross], [-1, 2, -some_flag, some_cross]):
        audit_orbit(clause)
    assert transport.orbit([]) == [{"clause": [], "transform_ids": list(transport.transform_ids)}]
    unsupported = set(range(1, model["variables"] + 1)) - transport.allowed_variables
    assert set(model["covered"].values()) <= unsupported
    for variable in unsupported | {model["variables"] + 1}:
        try:
            transport.map_literal(variable, "identity")
        except interface_symmetry.UnmappedVariableError:
            checks["unmapped_variables_rejected"] += 1
        else:
            raise AssertionError(("unmapped variable accepted", variable))
    for bad in (0, True, False, 1.5, "1"):
        try:
            transport.orbit([bad])
        except ValueError:
            checks["malformed_literals_rejected"] += 1
        else:
            raise AssertionError(("invalid literal accepted", bad))

    cut_path = Path("/tmp/w10-180210011b6a-packing/strategy/lazy-interface/cuts.jsonl")
    with cut_path.open("rb") as stream:
        prefix = stream.read(PREFIX_BYTES)
    assert len(prefix) == PREFIX_BYTES and sha256(prefix).hexdigest() == PREFIX_SHA
    prefix_cuts = [json.loads(line) for line in prefix.splitlines()]
    assert len(prefix_cuts) == 2239
    unique_images = set()
    orbit_sizes = Counter()
    for cut in prefix_cuts:
        clause, q = cut["clause"], cut["quadrant"]
        assert all(flag_to_q[abs(lit)] == q for lit in clause if abs(lit) in flag_to_q)
        orbit = audit_orbit(clause)
        orbit_sizes[len(orbit)] += 1
        for record in orbit:
            unique_images.add(tuple(record["clause"]))
            for g in record["transform_ids"]:
                new_q = transport.quadrant_maps[g][q]
                assert all(flag_to_q[abs(lit)] == new_q for lit in record["clause"] if abs(lit) in flag_to_q)

    core_path = BASE.parent / "strategy/quadrant-oracle-controls.json"
    core_audit = {"present": core_path.exists(), "oracle_search_not_rerun": True}
    if core_path.exists():
        core_raw = core_path.read_bytes()
        controls = json.loads(core_raw)
        records = []
        for row in controls["controls"]:
            if row["status"] != "UNSAT":
                continue
            assert row["learned_clause"] == [-v for v in row["core"]]
            q, clause = row["quadrant"], row["learned_clause"]
            assert all(flag_to_q[abs(lit)] == q for lit in clause if abs(lit) in flag_to_q)
            orbit = audit_orbit(clause)
            records.append({"quadrant": q, "core_length": len(row["core"]),
                            "positive_tile_literals": sum(0 < v <= 756 for v in clause),
                            "negative_tile_literals": sum(-756 <= v < 0 for v in clause),
                            "distinct_images": len(orbit), "sign_preservation_verified": True})
        core_audit.update(file=str(core_path), source_sha256=sha256(core_raw).hexdigest(), controls=records)

    receipt = {
        "schema": "a214294-independent-interface-d4-audit-v1",
        "status": "PASS",
        "base_cnf_sha256": BASE_SHA,
        "transport_file": str(Path(interface_symmetry.__file__)),
        "transport_source_sha256": sha256(Path(interface_symmetry.__file__).read_bytes()).hexdigest(),
        "audit_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "transport_manifest": transport.manifest(),
        "independent_construction": "2x2 signed permutation matrices around the board center (17,17), compared to every point and semantic-variable image",
        "checks": dict(checks),
        "audited_geometric_cut_prefix": {
            "bytes": PREFIX_BYTES, "lines": 2239, "sha256": PREFIX_SHA,
            "orbit_size_histogram": dict(sorted(orbit_sizes.items())),
            "unique_clauses_across_all_images": len(unique_images),
            "local_quadrant_flag_transport_checked": True,
        },
        "oracle_core_transport_controls": core_audit,
        "transport_proof": str(BASE / "INTERFACE_SYMMETRY_PROOF.md"),
        "no_solver_calls": True,
        "no_auxiliary_variable_symmetry_assumed": True,
        "no_Lean_kernel_check": True,
        "original_clause_validity_remains_a_separate_obligation": True,
    }
    output = BASE / "interface-symmetry-receipt.json"
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"receipt": str(output), **receipt}, indent=2))


if __name__ == "__main__":
    main()
