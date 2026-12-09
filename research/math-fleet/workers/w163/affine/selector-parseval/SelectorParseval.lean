import Mathlib

namespace W163.SelectorParseval

open scoped BigOperators

/-- Finite Parseval for an orthogonal real character system; no independence assumption. -/
theorem parseval {I X : Type*} [DecidableEq I] (s : Finset I) (t : Finset X)
    (w : I → ℝ) (χ : I → X → ℝ)
    (orth : ∀ i ∈ s, ∀ j ∈ s,
      (∑ x ∈ t, χ i x * χ j x) = if i = j then (t.card : ℝ) else 0) :
    (∑ x ∈ t, (∑ i ∈ s, w i * χ i x)^2) =
      (t.card : ℝ) * ∑ i ∈ s, (w i)^2 := by
  classical
  calc
    _ = ∑ x ∈ t, ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (χ i x * χ j x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ x ∈ t, (w i * w j) * (χ i x * χ j x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * (if i = j then (t.card : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.mul_sum, orth i hi j hj]
    _ = ∑ i ∈ s, (w i * w i) * (t.card : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [Ne.symm hji]
      · intro hni
        exact (hni hi).elim
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Orthogonality and a uniform squared-discrepancy budget imply the quadratic pivot bound. -/
theorem pivot_bound {I X : Type*} [DecidableEq I] (s : Finset I) (t : Finset X)
    (w : I → ℝ) (χ : I → X → ℝ) (a k : ℝ)
    (ht : t.Nonempty)
    (orth : ∀ i ∈ s, ∀ j ∈ s,
      (∑ x ∈ t, χ i x * χ j x) = if i = j then (t.card : ℝ) else 0)
    (hweight : 2*a ≤ ∑ i ∈ s, (w i)^2)
    (hpoint : ∀ x ∈ t, (∑ i ∈ s, w i * χ i x)^2 ≤ 4*k^2) :
    a ≤ 2*k^2 := by
  classical
  have hsum : (∑ x ∈ t, (∑ i ∈ s, w i * χ i x)^2) ≤
      (t.card : ℝ) * (4*k^2) := calc
    _ ≤ ∑ x ∈ t, 4*k^2 := Finset.sum_le_sum hpoint
    _ = _ := by simp
  rw [parseval s t w χ orth] at hsum
  have hp : 0 < (t.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ht
  have hw : (∑ i ∈ s, (w i)^2) ≤ 4*k^2 :=
    le_of_mul_le_mul_left hsum hp
  linarith

theorem integer_weight (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ)^2 := by
  rcases lt_trichotomy z 0 with h | h | h
  · have hz : z ≤ -1 := by omega
    have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith : (z : ℝ) ≤ 0)]
    nlinarith [mul_nonneg (show 0 ≤ -(z : ℝ) by linarith)
      (show 0 ≤ -(z : ℝ)-1 by linarith)]
  · simp [h]
  · have hz : 1 ≤ z := by omega
    have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith : 0 ≤ (z : ℝ))]
    nlinarith [mul_nonneg (show 0 ≤ (z : ℝ) by linarith)
      (show 0 ≤ (z : ℝ)-1 by linarith)]

theorem cubic_bound (k r c : ℕ) (hr : r ≤ 2*k*k)
    (hc : c ≤ 4*r*(k+1)) : c ≤ 8*k*k*(k+1) := by
  calc
    c ≤ 4*r*(k+1) := hc
    _ ≤ 4*(2*k*k)*(k+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
    _ = _ := by ring

#print axioms parseval
#print axioms pivot_bound
#print axioms integer_weight
#print axioms cubic_bound

end W163.SelectorParseval
