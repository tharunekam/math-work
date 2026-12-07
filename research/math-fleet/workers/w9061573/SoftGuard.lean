import Mathlib

namespace Erdos25SoftGuard

open Finset

/-- At one step the charged weight is bounded by the loss of the exponential
survival factor. The step also holds for zero increments. -/
theorem charge_one_step (s w : ℝ) :
    w * Real.exp (-(s+w)) ≤ Real.exp (-s) - Real.exp (-(s+w)) := by
  have lower := mul_le_mul_of_nonneg_right (Real.add_one_le_exp w)
    (Real.exp_pos (-(s+w))).le
  have combine : Real.exp w * Real.exp (-(s+w)) = Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [combine] at lower
  linarith only [lower]

/-- Summing charges against the *new* cumulative weight leaves at most one
unit of mass, independently of the number of marks. -/
theorem sum_charges (w : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, w i * Real.exp (-(∑ j ∈ range (i+1), w j)) ≤
      1 - Real.exp (-(∑ j ∈ range n, w j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := charge_one_step (∑ j ∈ range n, w j) (w n)
    simpa only [sum_range_succ] using
      (show (∑ i ∈ range n, w i * Real.exp (-(∑ j ∈ range (i+1), w j))) +
          w n * Real.exp (-((∑ j ∈ range n, w j)+w n)) ≤
          1 - Real.exp (-((∑ j ∈ range n, w j)+w n)) by linarith only [ih,h])

/-- The avoidance probability for independent marks, conditioned on the
underlying point, is the exponential of its total qualifying rate. -/
theorem avoidance_product {ι : Type*} (labels : Finset ι) (qualifies : ι → Prop)
    [DecidablePred qualifies] (rate : ι → ℝ) :
    (∏ i ∈ labels, if qualifies i then Real.exp (-(rate i)) else 1) =
      Real.exp (-(∑ i ∈ labels, if qualifies i then rate i else 0)) := by
  classical
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply prod_congr rfl
  intro i _
  by_cases hi : qualifies i <;> simp [hi]

/-- A uniform comparison for every realization of the random marked union
passes to its weighted average without a loss in the discrepancy. -/
theorem mixture_discrepancy {ι : Type*} (marks : Finset ι) (prob physical haar : ι → ℝ)
    (nonneg : ∀ i ∈ marks, 0 ≤ prob i) (total : ∑ i ∈ marks, prob i = 1)
    (err : ℝ) (bound : ∀ i ∈ marks, |physical i - haar i| ≤ err) :
    |(∑ i ∈ marks, prob i * physical i) - (∑ i ∈ marks, prob i * haar i)| ≤ err := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ marks, |prob i * physical i - prob i * haar i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ marks, prob i * err := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg i hi)]
      exact mul_le_mul_of_nonneg_left (bound i hi) (nonneg i hi)
    _ = err := by rw [← sum_mul, total, one_mul]

#print axioms sum_charges
#print axioms avoidance_product
#print axioms mixture_discrepancy

end Erdos25SoftGuard
