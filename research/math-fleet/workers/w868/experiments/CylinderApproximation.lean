import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

namespace W868.CylinderApproximation

open MeasureTheory Set

theorem finite_approximation {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : Measure ((i : I) → X i)) [IsFiniteMeasure μ]
    {A : Set ((i : I) → X i)} (hA : MeasurableSet A) {ε : ENNReal} (hε : 0 < ε) :
    ∃ (s : Finset I) (U : Set ((i : s) → X i)), MeasurableSet U ∧
      μ (symmDiff (cylinder s U) A) < ε := by
  have alg : IsSetAlgebra (measurableCylinders X) := {
    empty_mem := by simpa using compl_mem_measurableCylinders (univ_mem_measurableCylinders X)
    compl_mem := by intro s hs; exact compl_mem_measurableCylinders hs
    union_mem := by intro s t hs ht; exact union_mem_measurableCylinders hs ht }
  have cover : ∃ D : Set (Set ((i : I) → X i)), D.Countable ∧
      D ⊆ measurableCylinders X ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ}, countable_singleton _, ?_, ?_⟩
    · simpa using univ_mem_measurableCylinders X
    · simp
  obtain ⟨C, hC, hdist⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    alg.isSetRing cover generateFrom_measurableCylinders.symm hA hε
  obtain ⟨s, U, hU, rfl⟩ := (mem_measurableCylinders C).mp hC
  exact ⟨s, U, hU, hdist⟩

private theorem dense_fiber {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [Finite Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → Y} (hf : Measurable f) (U : Set Y) {A : Set Ω} (hA : MeasurableSet A)
    {c : ℝ} (hdense : c * μ.real (f ⁻¹' U) < μ.real (A ∩ f ⁻¹' U)) :
    ∃ y ∈ U, c * μ.real (f ⁻¹' {y}) < μ.real (A ∩ f ⁻¹' {y}) := by
  classical
  let B := U.toFinite.toFinset
  have memB (y : Y) : y ∈ B ↔ y ∈ U := Finite.mem_toFinset _
  have one (y : Y) : MeasurableSet (f ⁻¹' {y}) := hf (measurableSet_singleton _)
  have pw : (B : Set Y).PairwiseDisjoint (fun y => f ⁻¹' {y}) := by
    intro x _ y _ hxy
    exact Set.disjoint_left.mpr fun _ hx hy => hxy (hx.symm.trans hy)
  have pwa : (B : Set Y).PairwiseDisjoint (fun y => A ∩ f ⁻¹' {y}) := by
    intro x hx y hy hxy
    exact (pw hx hy hxy).mono inter_subset_right inter_subset_right
  have u : (⋃ y ∈ B, f ⁻¹' {y}) = f ⁻¹' U := by
    ext x
    simp [memB]
  have ua : (⋃ y ∈ B, A ∩ f ⁻¹' {y}) = A ∩ f ⁻¹' U := by
    rw [← u]
    ext x
    simp
  have sum := measureReal_biUnion_finset (μ := μ) pw (fun y _ => one y)
  have suma := measureReal_biUnion_finset (μ := μ) pwa (fun y _ => hA.inter (one y))
  rw [u] at sum
  rw [ua] at suma
  rw [sum, suma, Finset.mul_sum] at hdense
  by_contra! h
  exact hdense.not_ge (Finset.sum_le_sum fun y hy => h y ((memB y).mp hy))

/-- A positive measurable event in a Boolean product has density above 11/12
on a cylinder prescribing the value of every coordinate in one finite support. -/
theorem high_density_atom {I : Type*} (μ : Measure (I → Bool)) [IsFiniteMeasure μ]
    {A : Set (I → Bool)} (hA : MeasurableSet A) (pos : 0 < μ.real A) :
    ∃ (s : Finset I) (v : s → Bool),
      11 / 12 * μ.real (cylinder s {v}) < μ.real (A ∩ cylinder s {v}) := by
  have ep : 0 < ENNReal.ofReal (μ.real A / 30) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨s, U, hU, happ⟩ := finite_approximation μ hA ep
  let C : Set (I → Bool) := cylinder s U
  have hC : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders
    (cylinder_mem_measurableCylinders (α := fun _ : I => Bool) s U hU)
  have dist : μ.real (symmDiff C A) < μ.real A / 30 := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr happ
    change (μ (symmDiff (cylinder (α := fun _ : I => Bool) s U) A)).toReal < μ.real A / 30
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ μ.real A / 30)] using hh
  have err1 : μ.real (A \ C) ≤ μ.real (symmDiff C A) :=
    measureReal_mono fun _ hx => Or.inr hx
  have err2 : μ.real (C \ A) ≤ μ.real (symmDiff C A) :=
    measureReal_mono fun _ hx => Or.inl hx
  have ac : A \ C = A \ (A ∩ C) := by ext x; simp
  have ca : C \ A = C \ (A ∩ C) := by ext x; simp
  rw [ac, measureReal_sdiff inter_subset_left (hA.inter hC)] at err1
  rw [ca, measureReal_sdiff inter_subset_right (hA.inter hC)] at err2
  have dense : 11 / 12 * μ.real C < μ.real (A ∩ C) := by linarith
  obtain ⟨v, _, hv⟩ := dense_fiber μ (f := fun (x : I → Bool) (i : s) => x i.val)
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val) U hA dense
  exact ⟨s, v, hv⟩

end W868.CylinderApproximation

#print axioms W868.CylinderApproximation.finite_approximation
#print axioms W868.CylinderApproximation.high_density_atom
