import AnchorRadius

open scoped BigOperators
open Finset

namespace VegaTransport

variable {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A]

/-- The clipped mass controls feasibility; energy cannot increase when a nonnegative witness shrinks. -/
theorem sparse_half_of_clipped_mass (u v : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hc : (1:ℝ)/2 ≤ ∑ i, min (u i) (v i)) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      form A t t ≤ form A u u := by
  let a := fun i => min (u i) (v i)
  let m : ℝ := ∑ i, a i
  have hm : (1:ℝ)/2 ≤ m := hc
  have hp : 0 < m := by linarith
  let k := (1/2 : ℝ)/m
  have hk : 0 ≤ k := div_nonneg (by linarith) hp.le
  have hk1 : k ≤ 1 := (div_le_one hp).2 hm
  have ha : ∀ i, 0 ≤ a i := fun i => le_min (hu i) (hv i)
  let t := fun i => k * a i
  have ht : ∀ i, 0 ≤ t i := fun i => mul_nonneg hk (ha i)
  have hta : ∀ i, t i ≤ a i := fun i => mul_le_of_le_one_left (ha i) hk1
  have htu : ∀ i, t i ≤ u i := fun i => (hta i).trans (min_le_left _ _)
  refine ⟨t, fun i => ⟨ht i, (hta i).trans (min_le_right _ _)⟩, ?_, form_mono A ht ht htu htu⟩
  change (∑ i, k * a i) = 1/2
  rw [← mul_sum]
  exact div_mul_cancel₀ _ hp.ne'

/-- A witness dominated by the center and carrying excess mass gives a closed L¹ neighborhood. -/
theorem sparse_half_of_envelope (w u v : V → ℝ)
    (hu : ∀ i, 0 ≤ u i) (huw : ∀ i, u i ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1)
    (hr : (∑ i, |w i-v i|) ≤ 2*(∑ i, u i)-1) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      form A t t ≤ form A u u := by
  apply sparse_half_of_clipped_mass A u v hu hv
  have he : (∑ i, min (u i) (v i)) + ∑ i, max (u i-v i) 0 = ∑ i, u i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_total (u i) (v i) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  have hl := deficit_le_half_l1 w v u huw hw hv1
  linarith

end VegaTransport

#print axioms VegaTransport.sparse_half_of_clipped_mass
#print axioms VegaTransport.sparse_half_of_envelope
