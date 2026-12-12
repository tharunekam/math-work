#!/usr/bin/env python3
"""Read-only source/data review; never imports an emitter or runs Lean."""
import ast
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[6]
HERE = Path(__file__).resolve().parent
SOURCE = ROOT / "lemmas/E128Session82f0/GPathSupport"
EXPECTED = {
    "Defs.lean": "efc5f49296e7ad01c6345be998442a8e398956cbd28989bfd7e4810663192794",
    "Maps.lean": "f9cdec041d71fe8e6132804e99740b6dd7d36878b5d1a2f4a2d067de16a725e1",
    "Bridge.lean": "c3977ba0e9b4abe608a1359453936bdd0b44027fc3ec222bd0a5abd61dafa4df",
}


def binding(path):
    raw = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def compact(s):
    return "".join(s.split())


def literal_array(text, name):
    expr = re.search(r"private def " + name + r"[^\n]*:= (.*?)(?=\n\n)",
                     text, re.S).group(1)
    return ast.literal_eval(expr.replace("#[", "["))


source = {}
for name, sha in EXPECTED.items():
    path = SOURCE / name
    assert binding(path)["sha256"] == sha
    source[name] = path.read_bytes().decode("utf-8")

emitter_path = HERE / "gpath-preflight/emit_real.original.py"
assert binding(emitter_path)["sha256"] == "63fc7509f7143d32ebe5fb70ad786214510fdc96f4d55793055dd13465441105"
constants = {}
for node in ast.parse(emitter_path.read_bytes()).body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        if node.targets[0].id in {"N", "MASKS", "EDGES"}:
            constants[node.targets[0].id] = ast.literal_eval(node.value)
assert constants["N"] == 11
edges = constants["EDGES"]
masks = constants["MASKS"]
graph_path = HERE / "gpath-preflight/graph.original.json"
assert binding(graph_path)["sha256"] == "915ae7072a698326275f6b38a915bb5ea27c99aecf973dc0e5a2bcb60b84a088"
graph = json.loads(graph_path.read_bytes())
assert set(map(tuple, map(sorted, edges))) == set(map(tuple, map(sorted, graph["edges"])))
assert len(edges) == len(set(map(tuple, map(sorted, edges)))) == 20

defs, table, bridge = (source[n] for n in ["Defs.lean", "Maps.lean", "Bridge.lean"])
neighbors = literal_array(defs, "neighbors")
assert len(neighbors) == 11
actual_edges = {(i, j) for i in range(11) for j in range(11) if neighbors[i] >> j & 1}
expected_edges = {(i, j) for a, b in edges for i, j in [(a, b), (b, a)]}
assert actual_edges == expected_edges and len(actual_edges) == 40
assert literal_array(defs, "masks") == masks
assert all(not (m >> a & 1 and m >> b & 1) for m in masks for a, b in edges)
assert "def selected (i : X) : Bool := (643 : Nat).testBit i.val" in defs
assert "abbrev X := Fin 11\nabbrev W := X → ℝ" in defs
assert compact(re.search(r"def mass .*? := (.*?)\n\n", defs, re.S).group(1)) == compact(" + ".join(f"w {i}" for i in range(11)))
assert compact(re.search(r"def energy .*? := (.*?)\n\n", defs, re.S).group(1)) == compact("2 * (" + " + ".join(f"(w {a}) * (w {b})" for a, b in edges) + ")")
assert compact(re.search(r"def Extreme .*? :=(.*?)\n\n", defs, re.S).group(1)) == compact("∃ p : X, ∀ i, i ≠ p → h i = 0 ∨ h i = w i")
endpoint = defs.split("def Endpoint : Prop :=\n", 1)[1].split("\n\n", 1)[0]
bound_forms = re.findall(r"^    (w [^\n]+) ≤ 2/5 →$", endpoint, re.M)
assert len(bound_forms) == 16
for form, mask in zip(bound_forms, masks):
    assert [int(i) for i in re.findall(r"w (\d+)", form)] == [i for i in range(11) if mask >> i & 1]
assert "1/2 ≤ w 0 + w 1 + w 7 + w 9 →" in endpoint
assert "mass h = 1/2 ∧ Extreme w h ∧ energy h ≤ 1/25" in endpoint
assert "(∀ i, 0 ≤ w i) → mass w = 1 →" in endpoint
fresh_path = HERE / "integration-gpath11-fresh.input.log"
fresh = fresh_path.read_bytes().decode()
fresh_bounds = re.findall(r"\(h(\d+) : (w .*?) ≤ 2 / 5\)", fresh)
assert [int(mask) for mask, _ in fresh_bounds] == masks
assert [compact(form) for _, form in fresh_bounds] == [compact(form) for form in bound_forms]
assert "GPathReal.Extreme w h" in fresh

maps_path = HERE / "integration-gpath14-maps.input.json"
assert binding(maps_path)["sha256"] == "6fca3c7e9354f19f1a932bdf22d43aa711d13a0d7f3ef29f884d28661280efd0"
original_maps = json.loads(maps_path.read_bytes())["g_only_maxima"]
support_masks = literal_array(table, "supportMasks")
images = literal_array(table, "images")
assert support_masks == [row["mask"] for row in original_maps]
assert images == [row["map"] for row in original_maps]
assert len(images) == 14 and all(len(row) == 16 and all(0 <= v < 11 for v in row) for row in images)

# Direct finite translation of the immutable original W160Mask.adj definition.
def source_adj(i, j):
    if i < 8 and j < 8:
        return 3 <= (j + 8 - i) % 8 <= 5
    if i >= 8 and j < 8:
        return source_adj(j, i)
    if i < 8:
        t = j - 8
        return (t in (0, 3) and i < 3) or (t in (4, 1) and 3 <= i < 6) or (t in (2, 5) and 6 <= i)
    a, b = i - 8, j - 8
    return ((a < 6 and b < 6 and ((a + 1) % 6 == b or (b + 1) % 6 == a))
            or (a == 6 and b in (0, 4, 2, 7)) or (b == 6 and a in (0, 4, 2, 7))
            or (a == 7 and b in (3, 1, 5, 6)) or (b == 7 and a in (3, 1, 5, 6)))


original_path = ROOT / "verification/erdos128/session-82f0/inputs/inputs/W160Mask.lean"
assert binding(original_path)["sha256"] == "492602662f06ffc522a258291f1d08c9c26321271801fb4239c9ccc7222d0131"
rows = []
for k, (mask, image) in enumerate(zip(support_masks, images)):
    active = [i for i in range(16) if mask >> i & 1]
    active_edges = [(i, j) for i in active for j in active if i < j and source_adj(i, j)]
    assert all((image[i], image[j]) in actual_edges for i, j in active_edges)
    active_core = [i for i in active if i < 8]
    assert all(643 >> image[i] & 1 for i in active_core)
    rows.append({"row": k, "mask": mask, "active_vertices": len(active),
                 "active_undirected_edges": len(active_edges), "active_core_vertices": len(active_core)})

assert bridge.count("(target : Endpoint)") == 1
assert "(support : ∀ i, 0 < w i → gActive k i = true)" in bridge
assert "W160SupportLift.lift_half f R rel hR w hw t ht hm he" in bridge
assert "W160VegaRounding.mask_of_half w u hu hmu" in bridge
assert "def R" not in bridge
assert "let R : V → V → Prop := fun i j => adj i j ∧ 0 < w i ∧ 0 < w j" in bridge
for name, text in source.items():
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text), name

dependencies = [original_path, ROOT / "verification/erdos128/session-82f0/inputs/inputs/SupportLift.lean",
                ROOT / "verification/erdos128/session-82f0/inputs/inputs/Interpolation.lean"]
report = {
    "kind": "INDEPENDENT_CLAIMED_GPATH_SOURCE_REVIEW",
    "session_id": "sess-20261211-2255-82f0",
    "claim_commit": "af296abee02074f2b8234a782edbf2b73cfc4bcf",
    "status": "SOURCE_AND_FINITE_DATA_REVIEW_PASS_LEAN_PENDING",
    "source_files": [binding(SOURCE / name) for name in EXPECTED],
    "input_files": [binding(p) for p in [emitter_path, graph_path, maps_path, fresh_path] + dependencies],
    "generator": binding(ROOT / "verification/erdos128/session-82f0/gpath-support/generate_sources.py"),
    "method": "Read exact sources; parse only literal original AST assignments and new Lean literal arrays; independently compare endpoint bounds with the archived printed theorem. No emitter import/execution, donor-leaf generation, source edit, Lean process, or Git mutation.",
    "data": {"target_vertices": 11, "undirected_edges": 20, "ordered_edges": 40,
             "independent_bounds": 16, "support_rows": rows,
             "active_edge_occurrences_checked": sum(r["active_undirected_edges"] for r in rows),
             "all_map_entries_in_range": True, "modulo_11_does_not_change_any_map_entry": True},
    "endpoint": {"exact_normalized_donor_retained": True, "extreme_retained_in_premise": True,
                 "mass": "1", "half_mass": "1/2", "energy_bound": "1/25", "heavy_mask": 643,
                 "public_order_premise": False, "donor_discharged": False},
    "proof_review": [
        "The public adapter assumes the entire exact donor endpoint, all-coordinate nonnegativity, normalized original mass, original strict independence bound, strict original core mass above 1/2, and one chosen positive-support container.",
        "push_core_mass proves only the sufficient lower bound, using the active-core image fact and nonnegative noncore contributions. Equality of the masses is not assumed or required.",
        "For every donor independent Boolean set, its positive-weight source preimage is independent by the finite active-edge map theorem; zero source weights contribute nothing. Regrouping identifies its mass, so strict original independence supplies the donor weak 2/5 bound.",
        "endpoint_half applies all sixteen exact independent-mask bounds. Extreme remains in Endpoint but is not needed after obtaining a bounded fractional half.",
        "Fiber lifting is applied to the source relation restricted to two positive capacities. Its proof supplies 0 <= u <= w and mass 1/2; each excluded endpoint forces u=0, restoring original ordered energy exactly.",
        "The unchanged original mask_of_half theorem rounds the bounded fractional half to the registered choose/energy conclusion. There is no extra graph, homomorphism, heavy-image, orientation, or finite-data premise in the public adapter.",
        "Authors W9061605, W160, W9061604, W17 and the original Vega graph contributors retain the attribution present in the three sources."
    ],
    "remaining": ["Strict compile, fresh kernel replay, independent literal type and named standard-axiom gates remain necessary.",
                  "This conditional adapter alone does not authenticate/import the old GPath donor's complete object chain, discharge Endpoint, prove coverage of all positive supports, or prove registered sixteen-vertex H2."],
    "lean_acceptance": False, "registered_stock_verdict": None,
    "source_changes": [], "reviewer": "/root/audit_ready_swarm"
}
print(json.dumps(report, indent=2, sort_keys=True))
