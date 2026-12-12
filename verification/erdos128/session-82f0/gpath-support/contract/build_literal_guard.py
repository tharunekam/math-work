#!/usr/bin/env python3
"""Independently bind the GPath adapter to the original small emitter/map data.

SESSION_ID: sess-20261211-2255-82f0.
No original emitter is executed, no donor certificate is asserted, and no Lean
process is started. Only this independent guard and its source review are written.
"""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import re

SESSION = "sess-20261211-2255-82f0"
R = Path("/workspace/scratch/91ecf0fdc17d/proofscope-82f0")
D = Path(__file__).resolve().parent
P = R / "verification/erdos128/session-82f0/review/compact-checker/post-d1-handoff"
G = R / "lemmas/E128Session82f0/GPathSupport"


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def dump(path, value):
    path.write_bytes((json.dumps(value, sort_keys=True, indent=2) + "\n").encode())


def compact(s):
    return re.sub(r"\s+", "", s)


emitter_path = P / "gpath-preflight/emit_real.original.py"
emitter = emitter_path.read_bytes()
assert binding(emitter)["sha256"] == "63fc7509f7143d32ebe5fb70ad786214510fdc96f4d55793055dd13465441105"
constants = {}
for node in ast.parse(emitter.decode()).body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        key = node.targets[0].id
        if key in {"N", "MASKS", "EDGES"}:
            constants[key] = ast.literal_eval(node.value)
assert constants["N"] == 11
masks, edges = constants["MASKS"], constants["EDGES"]
assert len(masks) == 16 and len(set(masks)) == 16
assert len(edges) == 20 and len(set(edges)) == 20
graph_path = P / "gpath-preflight/graph.original.json"
graph = json.loads(graph_path.read_bytes())
assert graph["vertices"] == list(range(11))
assert {tuple(sorted(e)) for e in graph["edges"]} == {tuple(sorted(e)) for e in edges}
neighbors = [sum(1 << j for j in range(11) if (min(i, j), max(i, j)) in edges) for i in range(11)]
assert all(not (m >> i & 1 and m >> j & 1) for m in masks for i, j in edges)

full_maps_path = D / "three-targets.original.json"
full_maps = json.loads(full_maps_path.read_bytes())
assert binding(full_maps_path.read_bytes())["sha256"] == "3222c04486c8796e9eae859e0fc09227ab3172376900cefc1c9a26f3d4df7063"
map_input_path = P / "integration-gpath14-maps.input.json"
map_input = json.loads(map_input_path.read_bytes())
rows = map_input["g_only_maxima"]
assert rows == full_maps["g_only_maxima"]
assert map_input["source_commit"] == "e41203431801f356936e160a5f8003df51e532ad"
assert len(rows) == 14 and len({r["mask"] for r in rows}) == 14
assert all(len(r["map"]) == 16 and all(0 <= x < 11 for x in r["map"]) for r in rows)

defs = (G / "Defs.lean").read_bytes()
maps = (G / "Maps.lean").read_bytes()
bridge = (G / "Bridge.lean").read_bytes()
assert binding(defs)["sha256"] == "efc5f49296e7ad01c6345be998442a8e398956cbd28989bfd7e4810663192794"
assert binding(maps)["sha256"] == "f9cdec041d71fe8e6132804e99740b6dd7d36878b5d1a2f4a2d067de16a725e1"
assert binding(bridge)["sha256"].startswith("c3977ba0")
ds, ms = defs.decode(), maps.decode()
for name, values in [("neighbors", neighbors), ("masks", masks)]:
    literal = re.search(r"private def " + name + r" : Array Nat := #(\[[^\n]+\])", ds).group(1)
    assert ast.literal_eval(literal) == values
source_supports = ast.literal_eval(re.search(r"private def supportMasks : Array Nat := #(\[[^\n]+\])", ms).group(1))
source_images = re.search(r"private def images : Array \(Array Nat\) := (.*?)\n\ndef gActive", ms, re.S).group(1)
assert source_supports == [r["mask"] for r in rows]
assert ast.literal_eval(source_images.replace("#", "")) == [r["map"] for r in rows]


def mass(w):
    return " + ".join(f"{w} {i}" for i in range(11))


def energy(w):
    return "2 * (" + " + ".join(f"({w} {i}) * ({w} {j})" for i, j in edges) + ")"


def bound(m):
    return " + ".join(f"w {i}" for i in range(11) if m >> i & 1)


def vec(items):
    return "![" + ", ".join(map(str, items)) + "]"


literal_endpoint = "\n".join([
    "  ∀ (w : Fin 11 → ℝ), (∀ i, 0 ≤ w i) →",
    f"    ({mass('w')}) = 1 →",
    *[f"    {bound(m)} ≤ 2/5 →" for m in masks],
    "    1/2 ≤ w 0 + w 1 + w 7 + w 9 →",
    "    ∃ h : Fin 11 → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧",
    f"      ({mass('h')}) = 1/2 ∧",
    "      (∃ p : Fin 11, ∀ i, i ≠ p → h i = 0 ∨ h i = w i) ∧",
    f"      {energy('h')} ≤ 1/25",
])
source_endpoint = re.search(r"def Endpoint : Prop :=\n(.*?)\n\nprivate def neighbors", ds, re.S).group(1)
expanded = source_endpoint.replace("(w : W)", "(w : Fin 11 → ℝ)").replace("h : W", "h : Fin 11 → ℝ")
expanded = expanded.replace("mass w", "(" + mass("w") + ")").replace("mass h", "(" + mass("h") + ")")
expanded = expanded.replace("Extreme w h", "(∃ p : Fin 11, ∀ i, i ≠ p → h i = 0 ∨ h i = w i)")
expanded = expanded.replace("energy h", energy("h"))
assert compact(expanded) == compact(literal_endpoint)
assert compact(re.search(r"def energy \(w : W\) : ℝ := ([^\n]+)", ds).group(1)) == compact(energy("w"))

z = [
    "import E128Session82f0.GPathSupport.Bridge", "",
    "/- Independent original-contract guard. SESSION_ID: sess-20261211-2255-82f0.",
    "All donor clauses come from the pinned W9061605 emitter; all fourteen maps",
    "come from the pinned W160 data. The complete donor is an explicit premise.",
    "This guard asserts no donor certificate, all-support coverage, or registered target. -/", "",
    "set_option autoImplicit false", "set_option maxRecDepth 16000", "set_option maxHeartbeats 0",
    "noncomputable section", "", "namespace E128Expected82f0", "open scoped BigOperators", "",
    "def OriginalEndpoint : Prop :=", literal_endpoint, "",
    "def originalSupportMask : Fin 14 → Nat := " + vec(source_supports), "",
    "def originalActive (k : Fin 14) (i : W160VegaRounding.V) : Bool :=",
    "  (originalSupportMask k).testBit (match i with | .inl j => j.val | .inr j => 8 + j.val)", "",
    "private def originalImageLeft : Fin 14 → Fin 8 → Fin 11 :=",
    "  " + vec([vec(r["map"][:8]) for r in rows]), "",
    "private def originalImageRight : Fin 14 → Fin 8 → Fin 11 :=",
    "  " + vec([vec(r["map"][8:]) for r in rows]), "",
    "def originalImage (k : Fin 14) (i : W160VegaRounding.V) : Fin 11 :=",
    "  match i with | .inl j => originalImageLeft k j | .inr j => originalImageRight k j", "",
    "private def originalNeighbors : Fin 11 → Nat := " + vec(neighbors), "",
    "def originalRel (i j : Fin 11) : Prop := (originalNeighbors i).testBit j.val = true", "",
    "theorem endpoint_original_type : E128Session82f0.GPathSupport.Endpoint ↔ OriginalEndpoint := by",
    "  rfl", "",
    "theorem active_exact_type : ∀ (k : Fin 14) (i : W160VegaRounding.V),",
    "    E128Session82f0.GPathSupport.gActive k i = originalActive k i := by",
    "  decide +kernel", "",
    "theorem image_exact_type : ∀ (k : Fin 14) (i : W160VegaRounding.V),",
    "    E128Session82f0.GPathSupport.gImage k i = originalImage k i := by",
    "  decide +kernel", "",
    "theorem relation_exact_type : ∀ (i j : Fin 11),",
    "    E128Session82f0.GPathSupport.rel i j ↔ originalRel i j := by",
    "  decide +kernel", "",
    "theorem exact_type (target : OriginalEndpoint) (k : Fin 14)",
    "    (w : W160VegaRounding.V → ℝ)",
    "    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)",
    "    (hind : ∀ I : Finset W160VegaRounding.V,",
    "      (∀ x ∈ I, ∀ y ∈ I, ¬ W160VegaRounding.adj x y) → (∑ x ∈ I, w x) < 2/5)",
    "    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))",
    "    (support : ∀ i, 0 < w i → originalActive k i = true) :",
    "    ∃ (I : Finset W160VegaRounding.V) (j : W160VegaRounding.V),",
    "      j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧",
    "      1/2 - (∑ i ∈ I, w i) ≤ w j ∧",
    "      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by",
    "  apply E128Session82f0.GPathSupport.mask_of_gpath_table",
    "    (endpoint_original_type.mpr target) k w hw hn hind hheavy",
    "  intro i hi",
    "  rw [active_exact_type]",
    "  exact support i hi", "", "end E128Expected82f0", "",
]
guard = "\n".join(z).encode()
(D / "expected.lean").write_bytes(guard)
theorems = [
    "E128Session82f0.GPathSupport.endpoint_half",
    "E128Session82f0.GPathSupport.preserves_edges",
    "E128Session82f0.GPathSupport.core_image",
    "E128Session82f0.GPathSupport.push_core_mass",
    "E128Session82f0.GPathSupport.mask_of_gpath_table",
    "E128Expected82f0.endpoint_original_type",
    "E128Expected82f0.active_exact_type",
    "E128Expected82f0.image_exact_type",
    "E128Expected82f0.relation_exact_type",
]
report = {
    "session_id": SESSION, "kind": "INDEPENDENT_LITERAL_GPATH_CONTRACT_SOURCE_REVIEW",
    "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "claim_commit": "af296abee02074f2b8234a782edbf2b73cfc4bcf",
    "guard": binding(guard), "builder": binding(Path(__file__).read_bytes()),
    "original_inputs": [
        {"path": str(emitter_path.relative_to(R)), "commit": "f3cf526450479c738223ebe74b4e9262641d5741", **binding(emitter)},
        {"path": str(graph_path.relative_to(R)), "commit": "f3cf526450479c738223ebe74b4e9262641d5741", **binding(graph_path.read_bytes())},
        {"local_path": str(full_maps_path), "commit": "e41203431801f356936e160a5f8003df51e532ad",
         "path": "research/math-fleet/workers/w160/vega16/ten/registered-supports-920/all-induced-homomorphisms/three-targets.json",
         **binding(full_maps_path.read_bytes())},
        {"path": str(map_input_path.relative_to(R)), **binding(map_input_path.read_bytes())},
    ],
    "reviewed_adapter_sources": [{"path": str((G / name).relative_to(R)), **binding(raw)}
                                  for name, raw in [("Defs.lean", defs), ("Maps.lean", maps), ("Bridge.lean", bridge)]],
    "source_endpoint_after_explicit_mass_Extreme_energy_expansion_matches_guard": True,
    "independence_masks": masks, "edge_pairs": edges, "selected_path_labels": [0, 1, 7, 9],
    "support_masks": source_supports, "all_14_maps_match_original_source": True,
    "all_source_neighbor_bits_match_original_twenty_edges": True,
    "named_theorems": theorems, "runner_appends": "E128Expected82f0.exact_type",
    "complete_original_donor_remains_an_explicit_premise": True,
    "additional_homomorphism_or_donor_hypothesis_added": False,
    "original_emitter_executed": False, "local_Lean_process_started": False,
    "Lean_acceptance_claimed": False, "old_donor_artifact_acceptance_inferred": False,
    "registered_stock_verdict": None,
}
dump(D / "independent-review.json", report)
print(json.dumps({"guard": binding(guard), "named_audits_including_auto": len(theorems) + 1,
                  "report": binding((D / "independent-review.json").read_bytes())}, indent=2))
