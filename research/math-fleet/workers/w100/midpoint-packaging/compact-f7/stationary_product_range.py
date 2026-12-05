"""Use the quartic obstruction to annihilate the full stationary product range."""
from collections import defaultdict
from pathlib import Path
import gzip
import hashlib
import json
import re
import sys

p = Path(__file__).resolve().parent
work = p.parent
sys.path.insert(0, str(work/"packaging"))
from source_graph import command_nodes

g = "EuclideanMidpointRigidity."
roots = [g+n for n in ("fixed_product","QuarticOn.of_midpoint","K_neg_coeff")]
roots += ["MidpointCatalogBridge."+n for n in ("canonical_of_registered","smooth_lift","symmetric_tensor")]
cuts = {g+"polynomial_coordinate_stationary",g+"weighted_killing",g+"weighted_killing_order",g+"FixedAxis.weighted_killing",g+"FixedAxis.weighted_killing_order"}
f7 = (p/"F7.lean").read_bytes()
assert hashlib.sha256(f7).hexdigest() == "d9e1a10605d4cb0739713ec60be6aec48caf1e33eadf636eadd1cc26ca6e99a8"
lines = f7.decode().splitlines(keepends=True)
with gzip.open(work/"native-graph/native-exact-reachable.jsonl.gz","rt") as f:
    records = {r["name"]:r for r in map(json.loads,f)}
cuts.update(n for n in records if n.endswith((".weighted_killing",".weighted_killing_order")))
ranges = json.loads((work/"abstract-trajectory-graph/source-locations.json").read_bytes())["modules"]
seen, pending = set(), roots.copy()
while pending:
    name = pending.pop()
    if name in seen or name not in records or name in cuts:
        continue
    seen.add(name)
    pending.extend(records[name]["dependencies"])
assert set(roots)<=seen
known, keep = defaultdict(set), defaultdict(set)
for name, r in records.items():
    short = re.sub(r"^_private\..*?\.\d+\.","",name)
    known[r["module"]].add(short)
    if name in seen:
        keep[r["module"]].add(short)
parts = lines[:ranges[0]["start"]-1]
for span in ranges:
    u = span["module"]
    if u not in keep:
        continue
    body, nodes = command_nodes(u, "".join(lines[span["start"]-1:span["end"]]))
    omit = set()
    for node in nodes:
        if node.name in known[u] and node.name not in keep[u] and not any(n.startswith(node.name+".") for n in keep[u]):
            omit.update(range(node.start,node.end))
    parts += ["".join(v for i,v in enumerate(body) if i not in omit), "\n"]
source = "".join(parts)
i=source.index("theorem fixed_product {W")
j=source.index("\nend EuclideanMidpointRigidity",i)
old=source[i:j]
new=old.replace("theorem fixed_product {W","theorem fixed_product_of_stationary_range {W")
new=new.replace("(hQ : MidpointJetEquations W C)","(hQ : QuarticOn W C)")
new=new.replace("(hp : p ∈ W) (v : (Space d)) :", """(hp : p ∈ W)
    (rangeStationary : ∀ x ∈ W, ∀ a : Space d, fderiv ℝ C x (K (C p) u a) = 0) (v : Space d) :""")
i0=new.index("  have hkill")
i1=new.index("  have hs (",i0)
new=new[:i0]+"""  have hsp (x : Space d) (hx : x ∈ W) (a : Space d) : fderiv ℝ C x (B a) = 0 :=
    rangeStationary x hx a
"""+new[i1:]
new=new.replace("hQ.quartic","hQ")
assert new != old and "rangeStationary" in new and "polynomial_coordinate_stationary" not in new
source=source[:i]+new+source[j:]
wrapped=(p/"RegisteredFixedProduct.lean").read_text()
read=wrapped[wrapped.index("private theorem linear_readout_calculus"):wrapped.index("/-- For a raw catalog tensor")]
extract=wrapped[wrapped.index("  have coeff (y : Space d)"):wrapped.index("  have closed := fixed_product_from_scalar_amplitude")]
source=source.replace("import OMAStatements.S_arxiv_2609_07551","import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H2_R1",1)
source+="""
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
open EuclideanMidpointRigidity (Cubic K QuarticOn fixedDirections fixed_product_of_stationary_range)
namespace MidpointCatalogBridge.StationaryRange

"""+read+"""
theorem registered_stationary_range_slots : OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1.H2 := by
  intro d Ω B openΩ smooth sym midpoint p s hs sub z fixedZ y hy stationary v q hq l w
  obtain ⟨C, smoothC, agree⟩ := smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
    smooth (fun x hx ↦ symmetric_tensor (sym x hx))
  have hm := canonical_of_registered openΩ smooth.continuousOn smoothC agree midpoint
  have hQ := QuarticOn.of_midpoint openΩ (smoothC.of_le (by
    rw [← WithTop.coe_ofNat (α := ℕ∞) 2]
    exact WithTop.coe_le_coe.mpr le_top)) hm
"""+extract+"""
  have product (a : Space d) : K (C y) z a = B y z a :=
    congrArg (fun c : ConnectionTensor d ↦ c z a) (agree y (sub hy))
  have rangeStationary (x : Space d) (hx : x ∈ ball p s) (a : Space d) :
      fderiv ℝ C x (K (C y) z a) = 0 := by
    apply Subtype.ext
    change ((fderiv ℝ C x (K (C y) z a) : Cubic d) : ConnectionTensor d) = 0
    rw [coeff x (sub hx), product a]
    exact stationary a x hx
  have closed := fixed_product_of_stationary_range isOpen_ball (convex_ball p s) (smoothC.mono sub)
    (fun _ hx ↦ hQ (sub hx)) nativeFixed hy rangeStationary v
  have slots := (closed q hq).2 l w
  change ((fderiv ℝ C q l : Cubic d) : ConnectionTensor d) (K (C y) z v) w = 0 at slots
  rwa [coeff q (sub hq) l, product v] at slots

end MidpointCatalogBridge.StationaryRange
end

theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1.H2 :=
  MidpointCatalogBridge.StationaryRange.registered_stationary_range_slots
"""
dest=p/"child-stage/proofs/arxiv-2609.07551.R1.H2.R1.H2.R1.H2.lean"
dest.write_text(source)
print(json.dumps(dict(bytes=len(source.encode()),nodes=len(seen),modules=len(keep),sha256=hashlib.sha256(source.encode()).hexdigest())))
