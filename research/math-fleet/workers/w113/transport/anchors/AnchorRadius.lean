import Transport

open scoped BigOperators
open Finset

namespace VegaTransport
variable {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A]

/-- Half the L1 distance bounds the loss of any witness dominated by the center. -/
theorem deficit_le_half_l1 (w v s : V → ℝ) (hcap : ∀ i, s i ≤ w i)
    (hw : ∑ i, w i = 1) (hv : ∑ i, v i = 1) :
    (∑ i, max (s i - v i) 0) ≤ (∑ i, |w i - v i|) / 2 := by
  have hem : ∀ i, 2 * max (w i - v i) 0 = |w i - v i| + (w i - v i) := by
    intro i
    rcases le_total (w i - v i) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
  have hsum : 2 * (∑ i, max (w i - v i) 0) = ∑ i, |w i - v i| := by
    rw [mul_sum]
    simp_rw [hem]
    rw [sum_add_distrib, sum_sub_distrib, hw, hv, sub_self, add_zero]
  have hle : (∑ i, max (s i - v i) 0) ≤ ∑ i, max (w i - v i) 0 :=
    sum_le_sum fun i _ => max_le_max (sub_le_sub_right (hcap i) _) le_rfl
  linarith

theorem sparse_half_in_anchor_ball (w s v : V → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hcap : ∀ i, s i ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hw1 : ∑ i, w i = 1) (hv1 : ∑ i, v i = 1) (hs1 : ∑ i, s i = 1 / 2)
    (hq : form A s s ≤ 4 / 121) (hd : (∑ i, |w i - v i|) ≤ 42 / 3025) :
    ∃ t : V → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1 / 2 ∧
      form A t t ≤ 1 / 25 := by
  obtain ⟨t, hct, hmt, hqt⟩ := transfer A s v hs hv hs1 hv1
  have hl := deficit_le_half_l1 w v s hcap hw1 hv1
  exact ⟨t, hct, hmt, by linarith⟩

end VegaTransport

#print axioms VegaTransport.sparse_half_in_anchor_ball
