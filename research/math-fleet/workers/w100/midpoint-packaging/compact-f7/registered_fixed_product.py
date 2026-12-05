"""Derive the catalog fixed-product implication from the universal scalar jet law."""
import argparse
from collections import defaultdict
from pathlib import Path
import gzip
import hashlib
import json
import re
import sys

folder = Path(__file__).resolve().parent
work = folder.parent
sys.path.insert(0, str(work / "packaging"))
from source_graph import command_nodes

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--catalog-law", action="store_true", help="Include the unbundled quartic/sixth tensor law and its transfer")
args = parser.parse_args()

prefix = "EuclideanMidpointRigidity."
cut = prefix + "MidpointJetEquations.amplitude_constant"
roots = [prefix + name for name in ("fixed_product", "MidpointJetEquations.of_midpoint", "K_neg_coeff")]
roots += ["MidpointCatalogBridge." + name for name in ("smooth_lift", "symmetric_tensor", "canonical_of_registered")]

if args.catalog_law:
    import tensor_jet_interface as jets
    roots += [prefix + n for n in ("Jet.value_scale", "Jet.value_literal", "Jet.affineSixth", "Jet.higherSixth",
                                   "Jet.Tree.realize", "Jet.fieldDerivatives", "symmetricPart_apply", "listForm")]
old = (folder / "F7.lean").read_bytes()
new = (folder / "JointF10.lean").read_bytes()
assert hashlib.sha256(new).hexdigest() == "7bbd09343fc7fb6f4d70a9b2549b7024c7271bff10a2ed48829f63934b2f3fa9"
assert hashlib.sha256(old).hexdigest() == "d9e1a10605d4cb0739713ec60be6aec48caf1e33eadf636eadd1cc26ca6e99a8"
current = new.decode().splitlines(keepends=True)
ranges = json.loads((work / "abstract-trajectory-graph/source-locations.json").read_bytes())["modules"]
with gzip.open(work / "native-graph/native-exact-reachable.jsonl.gz", "rt") as stream:
    records = {row["name"]: row for row in map(json.loads, stream)}
import subprocess
delta = subprocess.run(["git", "diff", "--no-index", "--unified=0", str(folder/"F7.lean"), str(folder/"JointF10.lean")],
                       text=True, stdout=subprocess.PIPE, check=False)
assert delta.returncode == 1
changes = [(int(a),int(b or 1),int(d or 1)) for a,b,_,d in
           re.findall(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", delta.stdout, re.M)]
assert len(changes) == 8
def at(line):
    i = line + sum(added-removed for start,removed,added in changes
                   if (removed and start+removed-1<line) or (not removed and start<line))
    return i
seen = set()
pending = roots.copy()
while pending:
    name = pending.pop()
    if name not in records or name in seen:
        continue
    seen.add(name)
    if name != cut:
        pending.extend(records[name]["dependencies"])
seen.remove(cut)
assert set(roots) <= seen
known, keep = defaultdict(set), defaultdict(set)
for name, row in records.items():
    short = re.sub(r"^_private\..*?\.\d+\.", "", name)
    unit = row["module"]
    known[unit].add(short)
    if name in seen:
        keep[unit].add(short)
parts = current[:ranges[0]["start"]-1]
for span in ranges:
    unit = span["module"]
    if unit not in keep:
        continue
    low, high = at(span["start"])-1, at(span["end"])
    body, nodes = command_nodes(unit,"".join(current[low:high]))
    omit = set()
    for node in nodes:
        needed = node.name in keep[unit] or any(n.startswith(node.name+".") for n in keep[unit])
        if node.name in known[unit] and not needed:
            omit.update(range(node.start,node.end))
    parts += ["".join(l for j,l in enumerate(body) if j not in omit), "\n"]
source = "".join(parts)
fixed = (folder/"MidpointFixedIdeal.lean").read_text()
law = fixed[fixed.index("def JetScalarAmplitudeLaw"):fixed.index("theorem polynomial_coordinate_stationary (")]
replace = {
    "theorem polynomial_coordinate_stationary {W": law+"theorem polynomial_coordinate_stationary (scalarAmplitude : JetScalarAmplitudeLaw) {W",
    "(eq.mono hrV).amplitude_constant isOpen_ball (convex_ball _ _).isPreconnected (hG.mono hrV)":
     "scalarAmplitude _ _ _ isOpen_ball (convex_ball _ _).isPreconnected (hG.mono hrV) (eq.mono hrV)",
    "theorem fixed_product {W": "theorem fixed_product_from_scalar_amplitude (scalarAmplitude : JetScalarAmplitudeLaw) {W",
    "polynomial_coordinate_stationary hW hv hC hQ": "polynomial_coordinate_stationary scalarAmplitude hW hv hC hQ",
}
for before, after in replace.items():
    assert source.count(before) == 1, before
    source = source.replace(before,after)
native = (folder/"NativeReadoutFactor.lean").read_text()
native = native.replace("fun x ↦ by simpa only [one_mul] using bound x", "fun x ↦ by\n    change ‖read x‖ ≤ (1 : ℝ) * ‖x‖\n    simpa only [one_mul] using bound x")
native = native.replace("(openΩ.mem_nhds hy).mono fun q hq ↦ agree q hq", "(show ∀ᶠ q in 𝓝 y, q ∈ Ω from openΩ.mem_nhds hy).mono fun q hq ↦ agree q hq")
read = native[native.index("private theorem linear_readout_calculus"):native.index("theorem dimension_reduction_factor")]
coeff = native[native.index("  have coeff (y : Space d)"):native.index("  have fixed : D ≤ ")]
source += """
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
open EuclideanMidpointRigidity (Cubic MidpointJetEquations fixedDirections
  fixed_product_from_scalar_amplitude JetScalarAmplitudeLaw)
namespace MidpointCatalogBridge.FixedProduct

""" + read + """
/-- For a raw catalog tensor, pointwise multiplication preserves the common fixed
directions on every ball as soon as the universal scalar jet-amplitude law holds. -/
theorem registered_fixed_product (scalarAmplitude : JetScalarAmplitudeLaw) {d : ℕ}
    {Ω : Set (Space d)} {B : Space d → ConnectionTensor d} (openΩ : IsOpen Ω)
    (smooth : ContDiffOn ℝ ∞ B Ω) (sym : ∀ y ∈ Ω, CubicSymmetric (B y))
    (midpoint : MidpointInvariant Ω B) (p : Space d) (s : ℝ) (sub : ball p s ⊆ Ω)
    (z : Space d) (fixedZ : ∀ q ∈ ball p s, fderiv ℝ B q z = 0 ∧
      ∀ l w : Space d, (fderiv ℝ B q l) z w = 0) (y : Space d) (hy : y ∈ ball p s) (v : Space d) :
    ∀ q ∈ ball p s, fderiv ℝ B q (B y z v) = 0 ∧
      ∀ l w : Space d, (fderiv ℝ B q l) (B y z v) w = 0 := by
  obtain ⟨C, smoothC, agree⟩ := smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
    smooth (fun x hx ↦ symmetric_tensor (sym x hx))
  have hm := canonical_of_registered openΩ smooth.continuousOn smoothC agree midpoint
  have jets := MidpointJetEquations.of_midpoint openΩ smoothC hm
""" + coeff + """
  have nativeFixed : z ∈ fixedDirections C (ball p s) := by
    intro q hq
    refine ⟨Subtype.ext ((coeff q (sub hq) z).trans (fixedZ q hq).1), ?_⟩
    intro l w
    change ((fderiv ℝ C q l : Cubic d) : ConnectionTensor d) z w = 0
    rw [coeff q (sub hq) l]
    exact (fixedZ q hq).2 l w
  have closed := fixed_product_from_scalar_amplitude scalarAmplitude isOpen_ball (convex_ball p s)
    (smoothC.mono sub) (jets.mono sub) nativeFixed hy v
  have product : EuclideanMidpointRigidity.K (C y) z v = B y z v :=
    congrArg (fun c : ConnectionTensor d ↦ c z v) (agree y (sub hy))
  rw [← product]
  intro q hq
  obtain ⟨stationary, slots⟩ := closed q hq
  constructor
  · exact (coeff q (sub hq) _).symm.trans
      (congrArg (fun j : Cubic d ↦ (j : ConnectionTensor d)) stationary)
  · intro l w
    rw [← coeff q (sub hq) l]
    exact slots l w

#print axioms registered_fixed_product
end MidpointCatalogBridge.FixedProduct
end
"""
if args.catalog_law:
    source = source.replace("private theorem cubic_readout", "theorem cubic_readout")
    source += jets.jet + jets.bridge
    source += (folder/"raw_scalar_jet_transfer.lean.inc").read_text()
    source += (folder/"registered_fixed_product_raw.lean.inc").read_text()
raw = source.encode()
name = "RegisteredFixedProductRaw.lean" if args.catalog_law else "RegisteredFixedProduct.lean"
(folder/name).write_bytes(raw)
print(json.dumps(dict(bytes=len(raw),nodes=len(seen),modules=len(keep),sha256=hashlib.sha256(raw).hexdigest())))
