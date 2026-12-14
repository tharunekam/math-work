"""Independent exact-integer preflight of the original fifteen-cell extension.

This checks finite certificate arithmetic and source tokens only. It cannot
replace Lean elaboration or the independent kernel gate.
"""
import hashlib
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
GEOMETRY = REPO / "lemmas/E128Session3kmy/Geometry"
EXCEPTIONAL = REPO / "lemmas/E128Session3kmy/Exceptional"
sys.path.insert(0, str(HERE.parent / "history"))
from review_sources import TOKENS, mask_comments_and_literals


def array(text, name):
    found = re.search(r"^(?:private )?def " + re.escape(name) + r"\b[^\n]*? := (.*)$", text, re.M)
    assert found, name
    return json.loads(found.group(1).replace("!", "").replace("#", ""))


def main():
    texts = {name: (folder / (name + ".lean")).read_text() for name, folder in
             [("MeshFifteen", EXCEPTIONAL), ("FifteenAssembly", EXCEPTIONAL),
              ("CoversUnion", EXCEPTIONAL), ("ArchivedMesh", GEOMETRY), ("TenPacket", GEOMETRY)]}
    arrays = {name: array(texts["MeshFifteen"], name) for name in
              ("labels", "globalVertex", "vertex", "indices", "action", "normal", "witness", "leftTable", "rightTable")}
    vertices, labels, indices = arrays["vertex"], arrays["labels"], arrays["indices"]
    action, normals, witness = arrays["action"], arrays["normal"], arrays["witness"]
    assert len(labels) == len(set(labels)) == 15 and all(0 <= n < 1006 for n in labels)
    assert len(vertices) == 24 and all(len(row) == 10 for row in vertices)
    assert len(indices) == 15 and all(len(row) == 10 for row in indices)
    assert len(normals) == 12 and all(len(row) == 10 for row in normals)
    assert all(action[action[x]] == x for x in range(10))
    left = [[sum(vertices[v][action[x]] * normals[h][x] for x in range(10))
             for v in range(24)] for h in range(12)]
    right = [[sum(vertices[v][x] * normals[h][x] for x in range(10))
              for v in range(24)] for h in range(12)]
    assert left == arrays["leftTable"] and right == arrays["rightTable"]
    for source in range(15):
        for donor in range(15):
            normal = witness[source][donor]
            lhs = [left[normal][i] for i in indices[source]]
            rhs = [right[normal][i] for i in indices[donor]]
            assert max(lhs) <= 0 and min(lhs) < 0 and min(rhs) >= 0, (source, donor, normal)
    original_vertices = array(texts["ArchivedMesh"], "vertices")
    rows, cells = [array(texts["ArchivedMesh"], name) for name in ("rows", "cellArray")]
    masks = array(texts["TenPacket"], "neighbors")
    assert len(cells) == 1006
    assert all(original_vertices[g] == vertices[v] for v, g in enumerate(arrays["globalVertex"]))
    for source in range(15):
        for i in range(10):
            expected = vertices[indices[source][i]]
            assert expected == original_vertices[cells[labels[source]][i]]
            transformed = [expected[action[x]] for x in range(10)]
            assert sum(transformed) == 60
            for row in rows:
                assert sum(transformed[x] * row[x] for x in range(10)) >= 0
    assert all(((masks[action[x]] >> action[y]) & 1) == ((masks[x] >> y) & 1)
               for x in range(10) for y in range(10))
    for name in ("MeshFifteen", "CoversUnion", "FifteenAssembly"):
        stripped, _ = mask_comments_and_literals(texts[name])
        assert not re.search(r"(?<![\w'])" + "(?:" + "|".join(TOKENS) + r")(?![\w'])", stripped)
    report = {
        "schema_version": 1,
        "status": "EXACT_INTEGER_DATA_AND_SOURCE_REVIEW_PASSED_PENDING_LEAN",
        "session_id": "sess-20261214-0602-3kmy",
        "verified": {
            "exceptional_labels_distinct_below_1006": 15,
            "integer_left_and_right_table_entries": 2 * 12 * 24,
            "ordered_strict_separation_certificates": 225,
            "exceptional_mesh_vertex_coordinates": 15 * 10 * 10,
            "transformed_unit_mass_rows": 15 * 10,
            "transformed_heavy_row_inequalities": 15 * 10 * len(rows),
            "involution_coordinate_identities": 10,
            "graph_automorphism_ordered_pairs": 100,
            "forbidden_source_tokens_after_comment_stripping": 0,
        },
        "files": {name + ".lean": {"sha256": hashlib.sha256(text.encode()).hexdigest(),
                                      "bytes": len(text.encode())} for name, text in texts.items()},
        "noncomputability_review": "All Real-valued definitions in the three recovered modules are explicitly "
            "noncomputable (CoversUnion.blend and FifteenAssembly.image). Remaining definitions compute finite "
            "index, integer or Prop data. No missing noncomputable annotation was found.",
        "remaining_elaboration_risks": [
            "These three old modules were not reached in run47988183201, so no strict Lean or independent kernel acceptance is yet claimed.",
            "CoversUnion uses section typeclasses DecidableEq I and Nonempty I: continuous_blend explicitly omits both; "
            "other theorem lint behavior needs the strict compiler gate. No speculative binder edits were made.",
        ],
        "mathematical_scope": "MeshFifteen gives homogeneous strict separation for all225 ordered exceptional-cell "
            "pairs. CoversUnion.boundary extends positive coefficients to nonnegative boundary coefficients by "
            "closedness. FifteenAssembly.good_of_991 derives all1006 cell Good certificates from exactly the991 "
            "ordinary certificates; OriginalTenClass supplies those certificates.",
        "lean_commands_executed": False,
        "kernel_verdict": None,
    }
    (HERE / "integer-and-source-review.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report["verified"], sort_keys=True))


if __name__ == "__main__":
    main()
