"""Extract the horizontal patch and fixed-direction consequences of a scalar jet amplitude law."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
from collections import defaultdict

folder = Path(__file__).resolve().parent
work = folder.parent
sys.path.insert(0, str(work / "packaging"))
from source_graph import command_nodes, DECL

P = "EuclideanMidpointRigidity."
gradient = P + "LiftedSection.gradient_zero"
amplitude = P + "MidpointJetEquations.amplitude_constant"
mono = P + "MidpointJetEquations.mono"
extra = [mono, P+"K_neg_coeff", P+"K_sub_coeff", P+"amplitude_eq_of_unit_max", P+"LiftedSection.Maximizes", P+"LiftedSection.a"]
law = """class ScalarJetAmplitude : Prop where
  constant : ∀ (n : ℕ) (U : Set (Space n)) (G : Space n → Cubic n),
    IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ G U → MidpointJetEquations U G →
    ∃ a : ℝ, ∀ p ∈ U, amplitude (G p) = a
"""
new_gradient = """
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (S.isOpen.mem_nhds hp)
  obtain ⟨a, hc⟩ := ScalarJetAmplitude.constant d (Metric.ball p r) S.field
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (S.smooth.mono sub) (S.equations.mono sub)
  have agree : S.a =ᶠ[𝓝 p] fun _ ↦ a := by
    filter_upwards [Metric.ball_mem_nhds p hr, hmax] with q hq hqmax
    have h := amplitude_eq_of_unit_max (S.unit q (sub hq)) (S.positive q (sub hq)).le hqmax rfl
    exact h.symm.trans (hc q hq)
  exact agree.gradient_eq.trans (gradient_fun_const p a)
"""
new_amplitude = """
  exact ScalarJetAmplitude.constant d Ω C hΩ hconn hC hQ
"""
source = (folder / "F7.lean").read_bytes()
assert hashlib.sha256(source).hexdigest() == "d9e1a10605d4cb0739713ec60be6aec48caf1e33eadf636eadd1cc26ca6e99a8"
lines = source.decode().splitlines(keepends=True)
ranges = json.loads((work / "abstract-trajectory-graph/source-locations.json").read_bytes())["modules"]
with gzip.open(work / "native-graph/native-exact-reachable.jsonl.gz", "rt") as f:
    rows = {r["name"]:r for r in map(json.loads, f)}
native_local = """
noncomputable section
open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity

/-- The positive-amplitude stratum has a nonzero locally fixed product ideal in each neighborhood. -/
theorem local_fixed_ideal_from_jets [ScalarJetAmplitude] {d : ℕ}
    {Ω : Set (Space d)} {C : Space d → Cubic d} (hΩ : IsOpen Ω)
    (smoothC : ContDiffOn ℝ ∞ C Ω) (jets : MidpointJetEquations Ω C)
    (charts : ∀ q ∈ Ω, Nonempty (OrientedEndpointChart C q)) {a : ℝ}
    (positive : 0 < a) (height : ∀ x ∈ Ω, amplitude (C x) = a)
    {x : Space d} (hx : x ∈ Ω) {r : ℝ} (hr : 0 < r) :
    ∃ p ∈ Ω, p ∈ ball x r ∧ ∃ s : ℝ, 0 < s ∧ ball p s ⊆ Ω ∧
      ∃ D : Submodule ℝ (Space d), D ≠ ⊥ ∧ ∀ y ∈ ball p s, ∀ z ∈ D,
        fderiv ℝ C y z = 0 ∧ (∀ l v, K (fderiv ℝ C y l) z v = 0) ∧
        ∀ v, K (C y) z v ∈ D := by
  let U := Ω ∩ ball x r
  have hU : IsOpen U := hΩ.inter isOpen_ball
  obtain ⟨S, same, ne, inside, patch⟩ := exists_horizontal_patch hU ⟨x, hx, mem_ball_self hr⟩
    (smoothC.mono inter_subset_left) (jets.mono inter_subset_left)
    (fun q hq ↦ charts q hq.1) positive (fun q hq ↦ height q hq.1)
  obtain ⟨p, hp, s, hs, sub, w, hw, nonzero⟩ := patch.nonzero_fixed_directions ne
  rw [same] at hw
  let D := fixedDirections C (ball p s)
  have hD : D ≠ ⊥ := by
    intro zero
    have hbot : w ∈ (⊥ : Submodule ℝ (Space d)) := zero ▸ (show w ∈ D from hw)
    change w = 0 at hbot
    exact nonzero hbot
  have inΩ : ball p s ⊆ Ω := sub.trans (inside.trans inter_subset_left)
  refine ⟨p, (inside hp).1, (inside hp).2, s, hs, inΩ, D, hD, ?_⟩
  intro y hy z hz
  obtain ⟨axis, slots⟩ := hz y hy
  exact ⟨axis, slots, fun v ↦ fixed_product isOpen_ball (convex_ball p s)
    (smoothC.mono inΩ) (jets.mono inΩ) hz hy v⟩

#print axioms local_fixed_ideal_from_jets
end EuclideanMidpointRigidity
end
"""
def generate(title, roots, imported_axis=False):
    seen = set()
    pending = [P+n for n in roots] + extra
    while pending:
        name = pending.pop()
        if name in seen or name not in rows:
            continue
        seen.add(name)
        if name not in {amplitude, gradient} and not (imported_axis and name==P+"HorizontalPatch.fixed_stationary_axis"):
            pending.extend(rows[name]["dependencies"])
    affected = {amplitude, gradient} & seen
    while True:
        parents = {name for name in seen if affected.intersection(rows[name]["dependencies"])}
        if parents <= affected:
            break
        affected.update(parents)
    byname = defaultdict(set)
    kept = defaultdict(set)
    conditional = defaultdict(set)
    for name, row in rows.items():
        short = re.sub(r"^_private\..*?\.\d+\.", "", name)
        unit = row["module"]
        byname[unit].add(short)
        if name in seen:
            kept[unit].add(short)
        if name in affected:
            conditional[unit].add(short)
    parts = lines[:ranges[0]["start"]-1]
    edits = 0
    for span in ranges:
        unit = span["module"]
        if unit not in kept: continue
        module = "".join(lines[span["start"]-1:span["end"]])
        ml, nodes = command_nodes(unit,module)
        for node in reversed(nodes):
            name = node.name
            if imported_axis and name==P+"HorizontalPatch.fixed_stationary_axis":
                del ml[node.start:node.end]
            elif name in byname[unit] and name not in kept[unit] and not any(x.startswith(name+".") for x in kept[unit]):
                del ml[node.start:node.end]
            elif name in conditional[unit]:
                assert node.kind in {"theorem","lemma","def"}, (name,node.kind)
                body=node.text
                match=DECL.match(body)
                assert match
                body=body[:match.end()]+ " [ScalarJetAmplitude]" + body[match.end():]
                if name in {gradient,amplitude}:
                    head,sep,_=body.partition(":= by")
                    assert sep
                    body=head+sep+({gradient:new_gradient,amplitude:new_amplitude}[name])+"\n"
                start = next(i for i in range(node.start, node.end) if DECL.match(ml[i]))
                ml[start:node.end]=[body]
                edits += 1
            elif name==mono:
                ml[node.end:node.end]=[law,"\n"]
        parts.extend(["".join(ml),"\n"])
    out="".join(parts)
    if imported_axis:
        old="(H : HorizontalPatch S) (hne : S.domain.Nonempty) :\n    ∃ p ∈ S.domain, ∃ r : ℝ, 0< r ∧ ball p r ⊆ S.domain ∧ ∃ z"
        new="""(H : HorizontalPatch S) (hne : S.domain.Nonempty)
    (axis : ∃ p ∈ S.domain, ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ S.domain ∧
      ∀ x ∈ Metric.ball p r, fderiv ℝ S.field x (S.idempotent p) = 0) :
    ∃ p ∈ S.domain, ∃ r : ℝ, 0< r ∧ ball p r ⊆ S.domain ∧ ∃ z"""
        assert out.count(old)==1
        out=out.replace(old,new).replace(":= H.fixed_stationary_axis hne",":= axis")
    assert out.count("class ScalarJetAmplitude") == 1
    out=out.replace("FiniteDimensional.complete (𝕜 := ℝ)", "FiniteDimensional.complete ℝ (Cubic d)")
    out=out.replace("theorem amplitude_constant (hconn : IsPreconnected S.domain)", "theorem amplitude_constant [ScalarJetAmplitude] (hconn : IsPreconnected S.domain)")
    if title=="LocalFixedIdeal":
        out+=native_local
    out+="\n"+"\n".join("#print axioms "+P+n for n in roots)+"\n"
    filename=folder/(title+".lean")
    filename.write_text(out)
    print(json.dumps(dict(file=filename.name,nodes=len(seen),modules=len(kept),conditional=edits,utf8_bytes=len(out.encode()),sha256=hashlib.sha256(out.encode()).hexdigest())))
for title,roots,imported_axis in [
        ("HorizontalPatchExistence",["exists_horizontal_patch"],False),
        ("PatchFixedDirections",["HorizontalPatch.nonzero_fixed_directions"],False),
        ("NonzeroFixedFromStationaryAxis",["HorizontalPatch.nonzero_fixed_directions"],True),
        ("PatchStationaryAxis",["HorizontalPatch.fixed_stationary_axis"],False),
        ("LocalFixedIdeal",["exists_horizontal_patch","HorizontalPatch.nonzero_fixed_directions","fixed_product"],False)]:
    if len(sys.argv) == 1 or title in sys.argv[1:]:
        generate(title,roots,imported_axis)
