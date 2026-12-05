import W61FractionalCompact
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Uniform

/-! A finite random cut for graphs represented by consecutive pairs of endpoints. -/

namespace W61ShiftCut

open MeasureTheory Set W61FractionalCompact
open scoped ENNReal

variable {V W : Type*}

private noncomputable def fair : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private instance : IsProbabilityMeasure fair :=
  PMF.toMeasure.isProbabilityMeasure _

private theorem fair_singleton (b : Bool) : fair {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fair, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype_apply]

/-- Both prescribed bits appear with probability one quarter at distinct positions. -/
private theorem pair_mass {D : Type*} [Fintype D] (a b : D) (hab : a ≠ b) :
    Measure.pi (fun _ : D => fair) {ξ | ξ a = false ∧ ξ b = true} =
      (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
  classical
  let B (i : D) : Set Bool := if i = a then {false} else {true}
  have h : {ξ : D → Bool | ξ a = false ∧ ξ b = true} =
      (({a, b} : Finset D) : Set D).pi B := by
    ext ξ
    simp [Set.pi, B, hab, Ne.symm hab]
  rw [h, Measure.pi_pi_finset]
  simp [B, hab, Ne.symm hab, fair_singleton]

/-- A shift-graph representation assigns two distinct endpoints to each vertex.
Adjacent vertices must have the right endpoint of one equal to the left endpoint
of the other. Uniform independent bits on the finitely many endpoints of F then
produce a fractional cover of F with coverage (1/2)(1/2). -/
theorem finiteMarginals (G : SimpleGraph V) (left right : V → W)
    (different : ∀ v, left v ≠ right v)
    (consecutive : ∀ u v, G.Adj u v → right u = left v ∨ right v = left u) :
    FiniteMarginals G ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by
  classical
  intro F
  let ends := F.image left ∪ F.image right
  let bits := (↥ends → Bool)
  let bit (ξ : bits) (w : W) : Bool := if hw : w ∈ ends then ξ ⟨w, hw⟩ else false
  let A (ξ : bits) := F.filter fun v => bit ξ (left v) = false ∧ bit ξ (right v) = true
  let μ : Measure bits := Measure.pi fun _ : ↥ends => fair
  let q := μ.toPMF
  let e : bits ≃ Fin (Fintype.card bits) := Fintype.equivFin bits
  refine ⟨_, q.map e, fun j => A (e.symm j), ?_, ?_, ?_⟩
  · intro j
    exact Finset.filter_subset _ _
  · intro j u hu v hv hEdge
    have hU := (Finset.mem_filter.mp hu).2
    have hV := (Finset.mem_filter.mp hv).2
    rcases consecutive u v hEdge with h | h
    · exact Bool.noConfusion ((hU.2.symm.trans (congrArg (bit (e.symm j)) h)).trans hV.1)
    · exact Bool.noConfusion ((hV.2.symm.trans (congrArg (bit (e.symm j)) h)).trans hU.1)
  · intro v hv
    have hl : left v ∈ ends := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
    have hr : right v ∈ ends := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
    let a : ↥ends := ⟨left v, hl⟩
    let b : ↥ends := ⟨right v, hr⟩
    have hab : a ≠ b := fun he => different v (congrArg Subtype.val he)
    rw [PMF.toMeasure_map_apply e q _ (measurable_of_finite _) (Set.toFinite _).measurableSet]
    have hset : e ⁻¹' {j | v ∈ A (e.symm j)} =
        {ξ : bits | ξ a = false ∧ ξ b = true} := by
      ext ξ
      simp [A, bit, a, b, hv, hl, hr]
    rw [hset]
    change _ ≤ μ.toPMF.toMeasure _
    rw [Measure.toPMF_toMeasure]
    exact le_of_eq (pair_mass a b hab).symm


end W61ShiftCut
