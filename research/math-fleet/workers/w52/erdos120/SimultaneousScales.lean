module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Finite translate intersections and simultaneous prescribed relative scales. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos120.SimultaneousScales

/-- Some translate of either of two positive measurable sets meets the other in positive
measure. The shear on the product identifies the integral of the section measures. -/
theorem exists_positive_translate_inter {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSp : 0 < volume S) (hTp : 0 < volume T) :
    ∃ t : ℝ, 0 < volume (S ∩ (fun x : ℝ => t + x) ⁻¹' T) := by
  let f (z : ℝ × ℝ) := (z.1 + z.2, z.2)
  let μ : Measure ℝ := volume
  have hf : MeasurePreserving f (μ.prod μ) (μ.prod μ) := measurePreserving_add_prod μ μ
  let W := f ⁻¹' (T ×ˢ S)
  have hW : MeasurableSet W := hf.measurable (hT.prod hS)
  have hWpos : 0 < μ.prod μ W := by
    rw [show μ.prod μ W = μ.prod μ (T ×ˢ S) from hf.measure_preimage (hT.prod hS).nullMeasurableSet,
      Measure.prod_prod]
    exact ENNReal.mul_pos hTp.ne' hSp.ne'
  by_contra hall
  apply hWpos.ne'
  apply (Measure.measure_prod_null hW).mpr
  apply Filter.Eventually.of_forall
  intro t
  have hzero : volume (S ∩ (fun x : ℝ => t + x) ⁻¹' T) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp (fun h => hall ⟨t, h⟩))
  change volume (Prod.mk t ⁻¹' W) = 0
  have heq : Prod.mk t ⁻¹' W = S ∩ (fun x : ℝ => t + x) ⁻¹' T := by
    ext x
    exact and_comm
  rw [heq, hzero]

/-- A common positive compact core can be translated independently into each member of
a finite family of positive compact sets. -/
theorem finite_translates_common_core {ι : Type*} (I : Finset ι) (K : ι → Set ℝ)
    (hc : ∀ i ∈ I, IsCompact (K i)) (hp : ∀ i ∈ I, 0 < volume (K i)) :
    ∃ C : Set ℝ, IsCompact C ∧ 0 < volume C ∧
      ∀ i ∈ I, ∃ t : ℝ, MapsTo (fun x : ℝ => t + x) C (K i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨Icc 0 1, isCompact_Icc, by norm_num [Real.volume_Icc], by simp⟩
  | @insert i I hi ih =>
    obtain ⟨C, hC, hpos, hmap⟩ := ih
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => hp j (Finset.mem_insert_of_mem hj))
    have hiK := hc i (Finset.mem_insert_self i I)
    obtain ⟨t, ht⟩ := exists_positive_translate_inter hC.isClosed.measurableSet
      hiK.isClosed.measurableSet hpos (hp i (Finset.mem_insert_self i I))
    refine ⟨_, hC.inter_right (hiK.isClosed.preimage (continuous_const.add continuous_id)), ht, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨t, fun _ hx => hx.2⟩
    · obtain ⟨v, hv⟩ := hmap j hj
      exact ⟨v, fun _ hx => hv hx.1⟩

/-- If a pattern has an affine copy in every positive compact set, any finite list of
nonzero relative scales can be realized across separately prescribed positive compact
targets. The overall scale is shared, while each target receives its own translation. -/
theorem realizes_relative_scales {A : Set ℝ}
    (huniv : ∀ C : Set ℝ, IsCompact C → 0 < volume C →
      ∃ s b : ℝ, s ≠ 0 ∧ (fun x => s*x+b) '' A ⊆ C)
    {ι : Type*} (I : Finset ι) (K : ι → Set ℝ) (r : ι → ℝ)
    (hc : ∀ i ∈ I, IsCompact (K i)) (hp : ∀ i ∈ I, 0 < volume (K i))
    (hr : ∀ i ∈ I, r i ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ i ∈ I, ∃ b : ℝ, (fun x => (r i * s)*x+b) '' A ⊆ K i := by
  let L (i : ι) := (fun x : ℝ => r i * x) ⁻¹' K i
  have hL i (hi : i ∈ I) : IsCompact (L i) :=
    (Homeomorph.mulLeft₀ (r i) (hr i hi)).isCompact_preimage.mpr (hc i hi)
  have hLp i (hi : i ∈ I) : 0 < volume (L i) := by
    rw [show volume (L i) = _ from Real.volume_preimage_mul_left (hr i hi) (K i)]
    exact ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (hr i hi))), hp i hi⟩
  obtain ⟨C, hC, hpos, hall⟩ := finite_translates_common_core I L hL hLp
  obtain ⟨s, b, hs, hsub⟩ := huniv C hC hpos
  refine ⟨s, hs, ?_⟩
  intro i hi
  obtain ⟨t, ht⟩ := hall i hi
  refine ⟨r i * (t+b), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h : r i * (t+(s*x+b)) ∈ K i := ht (hsub ⟨x, hx, rfl⟩)
  convert! h using 1
  ring

end Erdos120.SimultaneousScales

#print axioms Erdos120.SimultaneousScales.exists_positive_translate_inter
#print axioms Erdos120.SimultaneousScales.finite_translates_common_core
#print axioms Erdos120.SimultaneousScales.realizes_relative_scales
