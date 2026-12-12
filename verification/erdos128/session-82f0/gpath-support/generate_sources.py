#!/usr/bin/env python3
"""Render only the claimed conditional GPath support adapter, never donor leaves."""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
INPUTS = HERE / "inputs"
OUT = ROOT / "lemmas/E128Session82f0/GPathSupport"
SESSION = "sess-20261211-2255-82f0"


def read_bound(path, expected):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected, path
    return raw


emitter = read_bound(INPUTS / "emit_real.original.py",
    "63fc7509f7143d32ebe5fb70ad786214510fdc96f4d55793055dd13465441105")
graph = json.loads(read_bound(INPUTS / "graph.original.json",
    "915ae7072a698326275f6b38a915bb5ea27c99aecf973dc0e5a2bcb60b84a088"))
maps = json.loads(read_bound(INPUTS / "integration-gpath14-maps.input.json",
    "6fca3c7e9354f19f1a932bdf22d43aa711d13a0d7f3ef29f884d28661280efd0"))["g_only_maxima"]
constants = {}
for node in ast.parse(emitter).body:
    if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
        name = node.targets[0].id
        if name in {"N", "MASKS", "EDGES"}:
            constants[name] = ast.literal_eval(node.value)
assert constants["N"] == 11
MASKS = constants["MASKS"]
EDGES = constants["EDGES"]
assert MASKS == [165, 297, 330, 360, 417, 594, 660, 676, 720, 834, 992, 1029, 1033, 1034, 1042, 1044]
assert len(EDGES) == len(set(tuple(sorted(e)) for e in EDGES)) == 20
assert set(tuple(sorted(e)) for e in EDGES) == set(tuple(sorted(e)) for e in graph["edges"])
assert len(maps) == 14 and all(len(r["map"]) == 16 for r in maps)
assert all(0 <= v < 11 for r in maps for v in r["map"])
assert [r["mask"] for r in maps] == [32638, 32671, 32719, 32733, 32750, 32755, 32764, 49022, 49055, 49103, 49117, 49134, 49139, 49148]


def arr(values):
    return "#[" + ", ".join(map(str, values)) + "]"


def form(mask, var="w"):
    return " + ".join(f"{var} {i}" for i in range(11) if mask >> i & 1)


neighbors = [sum(1 << j for j in range(11) if i != j and tuple(sorted((i, j))) in set(tuple(sorted(e)) for e in EDGES)) for i in range(11)]
energy = "2 * (" + " + ".join(f"(w {i}) * (w {j})" for i, j in EDGES) + ")"
credit = f"""/- Session {SESSION}. Conditional support adapter only.
The donor statement/graph/energy follow the immutable W9061605 GPath emitter
f3cf526450479c738223ebe74b4e9262641d5741; all fourteen maps follow W160.
W9061604 certificate/search, W160 fiber lift, W17 rounding, and the original
@AmfixXx/@sanchan Vega graph credits are preserved. No donor certificate or
registered sixteen-vertex theorem is asserted by this conditional module. -/"""
header = credit + "\n\nset_option autoImplicit false\nnoncomputable section\n\nnamespace E128Session82f0.GPathSupport\nopen scoped BigOperators\n\n"
defs = "import Interpolation\n\n" + header
defs += "abbrev X := Fin 11\nabbrev W := X → ℝ\n\n"
defs += f"def mass (w : W) : ℝ := {form(2047)}\n\n"
defs += f"def energy (w : W) : ℝ := {energy}\n\n"
defs += "def Extreme (w h : W) : Prop :=\n  ∃ p : X, ∀ i, i ≠ p → h i = 0 ∨ h i = w i\n\n"
defs += "/-- Exactly the original normalized endpoint, including Extreme and all sixteen bounds. -/\n"
defs += "def Endpoint : Prop :=\n  ∀ (w : W), (∀ i, 0 ≤ w i) → mass w = 1 →\n"
for m in MASKS:
    defs += f"    {form(m)} ≤ 2/5 →\n"
defs += "    1/2 ≤ w 0 + w 1 + w 7 + w 9 →\n    ∃ h : W, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧\n      mass h = 1/2 ∧ Extreme w h ∧ energy h ≤ 1/25\n\n"
defs += f"private def neighbors : Array Nat := {arr(neighbors)}\n\n"
defs += "def rel (i j : X) : Prop := (neighbors[i.val]!).testBit j.val = true\n\n"
defs += "instance : DecidableRel rel := fun i j =>\n  inferInstanceAs (Decidable ((neighbors[i.val]!).testBit j.val = true))\n\n"
defs += f"private def masks : Array Nat := {arr(MASKS)}\n\n"
defs += "def independentMask (r : Fin 16) (i : X) : Bool := (masks[r.val]!).testBit i.val\n\n"
defs += "def selected (i : X) : Bool := (643 : Nat).testBit i.val\n\n"
defs += "set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\ntheorem independentMask_independent : ∀ (r : Fin 16) (i j : X),\n    independentMask r i = true → independentMask r j = true → ¬ rel i j := by\n  decide +kernel\n\n"
defs += "theorem mass_eq_sum (w : W) : mass w = ∑ i, w i := by\n  norm_num [mass, Fin.sum_univ_succ, Fin.succ] ; ring1!\n\n"
defs += "theorem selected_sum (w : W) :\n    (∑ i, if selected i then w i else 0) = w 0 + w 1 + w 7 + w 9 := by\n  norm_num [selected, Fin.sum_univ_succ, Fin.succ, Nat.testBit_eq_decide_div_mod_eq] ; ring1!\n\n"
defs += "theorem edge_eq_energy (w : W) :\n    W160Interpolation.edge rel w w = energy w := by\n  norm_num [W160Interpolation.edge, rel, neighbors, energy, Fin.sum_univ_succ,\n    Fin.succ, Nat.testBit_eq_decide_div_mod_eq] ; ring1!\n\n"
defs += "theorem endpoint_half (target : Endpoint) (w : W)\n    (hw : ∀ i, 0 ≤ w i) (hm : (∑ i, w i) = 1)\n    (hind : ∀ a : X → Bool,\n      (∀ i j, a i = true → a j = true → ¬ rel i j) →\n      (∑ i, if a i then w i else 0) ≤ 2/5)\n    (hh : 1/2 ≤ ∑ i, if selected i then w i else 0) :\n    ∃ t : W, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = 1/2 ∧\n      W160Interpolation.edge rel t t ≤ 1/25 := by\n  have hm' : mass w = 1 := (mass_eq_sum w).trans hm\n  have hh' : 1/2 ≤ w 0 + w 1 + w 7 + w 9 := by\n    simpa only [selected_sum] using hh\n  obtain ⟨t, ht, hmass, _hextreme, he⟩ := target w hw hm'\n"
for r, m in enumerate(MASKS):
    defs += f"    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,\n        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using\n      hind (independentMask {r}) (independentMask_independent {r}))\n"
defs += "    hh'\n  exact ⟨t, ht, (mass_eq_sum t).symm.trans hmass, (edge_eq_energy t).le.trans he⟩\n\n"
defs += "end E128Session82f0.GPathSupport\n"

table = "import E128Session82f0.GPathSupport.Defs\nimport W160Mask\n\n" + header
table += "private def label : W160VegaRounding.V → Nat\n  | .inl i => i.val\n  | .inr i => 8 + i.val\n\n"
table += f"private def supportMasks : Array Nat := {arr(r['mask'] for r in maps)}\n\n"
table += "private def images : Array (Array Nat) := #[\n  " + ",\n  ".join(arr(r["map"]) for r in maps) + "\n]\n\n"
table += "def gActive (k : Fin 14) (i : W160VegaRounding.V) : Bool :=\n  (supportMasks[k.val]!).testBit (label i)\n\n"
table += "def gImage (k : Fin 14) (i : W160VegaRounding.V) : X :=\n  ⟨((images[k.val]!)[label i]!) % 11, Nat.mod_lt _ (by decide)⟩\n\n"
table += "set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\ntheorem preserves_edges : ∀ (k : Fin 14) (i j : W160VegaRounding.V),\n    gActive k i = true → gActive k j = true → W160VegaRounding.adj i j →\n    rel (gImage k i) (gImage k j) := by decide +kernel\n\n"
table += "set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\ntheorem core_image : ∀ (k : Fin 14) (p : Fin 8),\n    gActive k (.inl p) = true → selected (gImage k (.inl p)) = true := by\n  decide +kernel\n\n"
table += "end E128Session82f0.GPathSupport\n"

OUT.mkdir(parents=True, exist_ok=True)
for name, source in [("Defs.lean", defs), ("Maps.lean", table)]:
    (OUT / name).write_text(source)
manifest = {"kind": "GPATH_CONDITIONAL_SOURCE_GENERATION", "session_id": SESSION,
    "claim_commit": "af296abee02074f2b8234a782edbf2b73cfc4bcf",
    "original_emitter_executed": False, "original_donor_leaves_generated": False,
    "static_source_constants_only": True, "donor_remains_explicit": True,
    "exact_masks": MASKS, "exact_edges": EDGES,
    "support_masks": [r["mask"] for r in maps], "lean_acceptance": False,
    "files": [{"path": str((OUT / n).relative_to(ROOT)),
        "bytes": (OUT / n).stat().st_size,
        "sha256": hashlib.sha256((OUT / n).read_bytes()).hexdigest()}
        for n in ["Defs.lean", "Maps.lean"]]}
(HERE / "generation.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps(manifest["files"], indent=2))
