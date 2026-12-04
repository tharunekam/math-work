import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A normalized finite template for Vega13

Scale fixed fractions of the available vertex weights to exactly one half.
Capacity is a single linear inequality. The cost condition is a homogeneous
quadratic inequality, so the same integer certificate checker can verify it.
-/

namespace W22Vega13

open scoped BigOperators

theorem sparse_half_of_normalized_template
    {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]
    (w h : V → ℝ) (H : ℝ) (hH : 0 < H) (hw : ∀ i, 0 ≤ w i)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H)
    (hcapacity : H ≤ 2 * ∑ i, h i * w i)
    (hcost : 25 * (∑ i, ∑ j,
      if R i j then (h i * w i) * (h j * w j) else 0) ≤
        4 * (∑ i, h i * w i) ^ 2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * (∑ i, ∑ j, if R i j then s i * s j else 0) ≤ 1 := by
  let T : ℝ := ∑ i, h i * w i
  have hcap : H ≤ 2 * T := hcapacity
  have hT : 0 < T := by linarith
  have hden : 0 < 2 * T := by positivity
  let s : V → ℝ := fun i => h i * w i / (2 * T)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    refine ⟨div_nonneg (mul_nonneg (hh i).1 (hw i)) hden.le, ?_⟩
    apply (div_le_iff₀ hden).2
    calc
      h i * w i ≤ (2 * T) * w i :=
        mul_le_mul_of_nonneg_right (le_trans (hh i).2 hcap) (hw i)
      _ = _ := mul_comm _ _
  · change (∑ i, h i * w i / (2 * T)) = 1 / 2
    rw [← Finset.sum_div]
    change T / (2 * T) = 1 / 2
    field_simp [ne_of_gt hT]
  · let q : ℝ := ∑ i, ∑ j, if R i j then (h i * w i) * (h j * w j) else 0
    have hq : 25 * q ≤ 4 * T ^ 2 := hcost
    have heq : (∑ i, ∑ j, if R i j then s i * s j else 0) = q / (2 * T) ^ 2 := by
      dsimp only [q]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : R i j
      · simp only [if_pos hij, s, div_mul_div_comm, pow_two]
      · simp only [if_neg hij, zero_div]
    rw [heq, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hden)).2
    nlinarith only [hq]

#print axioms sparse_half_of_normalized_template

end W22Vega13
