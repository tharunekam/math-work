import Mathlib

open scoped BigOperators

namespace W57.FaceDiscrepancy

/-- Discrete weighted second-moment interface. The geometric periodization
and the passage to normalized torus measure are separate obligations. -/
theorem weighted_second_moment {ι : Type*} (s : Finset ι)
    (w x : ι → ℝ) (q : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ q) :
    (∑ i ∈ s, w i * (x i)^2) ≤ q * (∑ i ∈ s, w i * x i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hmul := mul_le_mul_of_nonneg_right (hx i hi).2 (hx i hi).1
  have h := mul_le_mul_of_nonneg_left hmul (hw i hi)
  calc
    w i * (x i)^2 = w i * (x i * x i) := by ring
    _ ≤ w i * (q * x i) := h
    _ = q * (w i * x i) := by ring

/-- A positive-mass deficit makes the weighted mean strictly smaller. -/
theorem strict_weighted_mean {ι : Type*} (s : Finset ι)
    (w x : ι → ℝ) (q : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, x i ≤ q)
    (hstrict : ∃ i ∈ s, 0 < w i ∧ x i < q) :
    (∑ i ∈ s, w i * x i) < q * (∑ i ∈ s, w i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i hi
    calc
      w i * x i ≤ w i * q := mul_le_mul_of_nonneg_left (hx i hi) (hw i hi)
      _ = q * w i := mul_comm _ _
  · obtain ⟨i, hi, hwi, hxi⟩ := hstrict
    refine ⟨i, hi, ?_⟩
    calc
      w i * x i < w i * q := mul_lt_mul_of_pos_left hxi hwi
      _ = q * w i := mul_comm _ _

/-- Strict real count bounds convert to an integer surplus. -/
theorem integer_gain (q f : ℤ) (mu b : ℝ)
    (hq : mu+b ≤ (q : ℝ)) (hf : (f : ℝ) < mu+b) : f+1 ≤ q := by
  have hreal : (f : ℝ) < (q : ℝ) := lt_of_lt_of_le hf hq
  have hint : f < q := by exact_mod_cast hreal
  omega

/-- Lower estimates for independent capacities preserve the positive budget. -/
theorem capacity_budget_mono {ι : Type*} (s : Finset ι)
    (l q f : ι → ℤ) (c : ℤ)
    (hl : ∀ i ∈ s, l i ≤ q i)
    (h : (∑ i ∈ s, max 0 (q i-f i)) < c) :
    (∑ i ∈ s, max 0 (l i-f i)) < c := by
  apply lt_of_le_of_lt _ h
  apply Finset.sum_le_sum
  intro i hi
  exact max_le_max le_rfl (sub_le_sub_right (hl i hi) (f i))

#print axioms weighted_second_moment
#print axioms strict_weighted_mean
#print axioms integer_gain
#print axioms capacity_budget_mono

end W57.FaceDiscrepancy
