import WilsonSiteGluing
import WilsonReflectionLaw
import WilsonIndependentLinks

noncomputable section
namespace W9061591.WilsonReflection
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory

abbrev Bond (l : ℕ+) := Site l × Axis

def prepare {g : GaugeGroup} {l : ℕ+} (h : ℕ) (t : Axis) (B U : Configuration g l) : Configuration g l :=
  fun e => if edgeSide h t e.1 e.2 = .fixed then B e else U e

theorem prepared_common {g : GaugeGroup} {l : ℕ+} (h : ℕ) (t : Axis)
    (B U V : Configuration g l) (x : Site l) (i : Axis) (bd : edgeSide h t x i = .fixed) :
    prepare h t B U (x,i) = prepare h t B V (x,i) := by simp [prepare,bd]

def bondSource {l : ℕ+} (h : ℕ) (t : Axis) (k : Bond l) : tripleIndex (Bond l) :=
  match edgeSide h t k.1 k.2 with
  | .fixed => .inl k
  | .positive => .inr (.inl k)
  | .negative => .inr (.inr (edge t k))

theorem bondSource_injective {l : ℕ+} (h : ℕ) (t : Axis) :
    Function.Injective (bondSource (l := l) h t) := by
  let recover : tripleIndex (Bond l) → Bond l := Sum.elim id (Sum.elim id (edge t))
  have left : Function.LeftInverse recover (bondSource h t) := by
    intro k
    cases s : edgeSide h t k.1 k.2 <;> simp [bondSource,s,recover,edge_twice]
  exact left.injective

def replicas {g : GaugeGroup} {l : ℕ+} (h : ℕ) (t : Axis)
    (q : Configuration g l × Configuration g l × Configuration g l) :=
  glue h t (prepare h t q.1 q.2.1) (prepare h t q.1 q.2.2)

theorem replicas_prior {g : GaugeGroup} {l : ℕ+} {h : ℕ} (pos : 0 < h) (even : l.val=2*h)
    (t : Axis) (haar : Measure g.image) [IsProbabilityMeasure haar] [Measure.IsInvInvariant haar] :
    let π := Measure.pi (fun _ : Bond l => haar)
    MeasurePreserving (replicas (g := g) (l := l) h t) (π.prod (π.prod π)) π := by
  let π := Measure.pi (fun _ : Bond l => haar)
  let sel := bondSource (l := l) h t
  let flip (k : Bond l) (a : g.image) := if edgeSide h t k.1 k.2 = .negative ∧ k.2=t then a⁻¹ else a
  have sf (k : Bond l) : MeasurePreserving (flip k) haar haar := by
    by_cases z : edgeSide h t k.1 k.2 = .negative ∧ k.2=t
    · simpa only [flip,if_pos z] using measurePreserving_inv haar
    · simpa only [flip,if_neg z] using MeasurePreserving.id haar
  have selected := (iid_coordinates haar sel (bondSource_injective h t)).comp
    (packTriple_measure (I := Bond l) haar)
  have mp := (measurePreserving_pi (fun _ : Bond l => haar) (fun _ => haar) sf).comp selected
  have eq : (fun q : Configuration g l × Configuration g l × Configuration g l =>
      fun k : Bond l => flip k ((packTriple q) (sel k))) = replicas h t := by
    funext q ⟨x,i⟩
    cases z : edgeSide h t x i with
    | fixed => simp [replicas,glue,prepare,flip,sel,bondSource,packTriple,z]
    | positive => simp [replicas,glue,prepare,flip,sel,bondSource,packTriple,z]
    | negative =>
      have p := reflected_edge_side pos even t x i
      rw [z] at p
      by_cases same : i=t
      · subst i
        simp only [if_pos rfl,Side.opposite] at p
        simp [replicas,glue,prepare,reflectConfig,flip,sel,bondSource,edge,packTriple,z,p]
      · simp only [if_neg same,Side.opposite] at p
        simp [replicas,glue,prepare,reflectConfig,flip,sel,bondSource,edge,packTriple,z,p,same]
  change MeasurePreserving (fun q k => flip k ((packTriple q) (sel k))) (π.prod (π.prod π)) π at mp
  exact eq ▸ mp

end W9061591.WilsonReflection
end
