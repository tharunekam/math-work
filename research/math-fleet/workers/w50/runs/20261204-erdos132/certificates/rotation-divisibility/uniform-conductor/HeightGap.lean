import Mathlib

namespace Erdos132.RotationHeight

/-- Sum a bounded family of local inequalities after taking logarithms.
    Both local archimedean allowances and local weights are already included. -/
theorem weighted_gap {ι : Type*} (places : Finset ι) (g : ℝ)
    (income mass allowance : ι → ℝ)
    (product_formula : ∑ v ∈ places, income v = 0)
    (local_bound : ∀ v ∈ places, income v + g * mass v ≤ allowance v) :
    g * (∑ v ∈ places, mass v) ≤ ∑ v ∈ places, allowance v := by
  have h := Finset.sum_le_sum local_bound
  rw [Finset.sum_add_distrib, product_formula, zero_add, ← Finset.mul_sum] at h
  exact h

/-- If consecutive free-exponent gaps have bounded height, so does the span. -/
theorem span_of_gaps (b : ℕ → ℝ) (height cap : ℝ) (k : ℕ)
    (gaps : ∀ i < k, (b (i+1) - b i) * height ≤ cap) :
    (b k - b 0) * height ≤ (k : ℝ) * cap := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => gaps i (Nat.lt_succ_of_lt hi))
    have last := gaps k (Nat.lt_succ_self k)
    push_cast
    linarith

end Erdos132.RotationHeight
