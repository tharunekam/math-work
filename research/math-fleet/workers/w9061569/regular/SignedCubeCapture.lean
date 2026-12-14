import Mathlib

namespace Erdos552

theorem signed_cube_scaled_cutoff (x s e : ℝ)
    (hs : 0 < s) (hx : x ≤ s) :
    x^3/s ≤ if e < x then x^2 else (e/s)*x^2 := by
  by_cases h : e < x
  · rw [if_pos h]
    have h1 : x/s ≤ 1 := (div_le_iff₀ hs).2 (by simpa using hx)
    calc
      x^3/s = (x/s)*x^2 := by ring
      _ ≤ 1*x^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring
  · rw [if_neg h]
    have h1 : x/s ≤ e/s := div_le_div_of_nonneg_right (le_of_not_gt h) hs.le
    calc
      x^3/s = (x/s)*x^2 := by ring
      _ ≤ (e/s)*x^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem signed_cube_two_sides (x s c e : ℝ)
    (hs : 0 < s) (hc : 0 < c) (he : 0 ≤ e)
    (hx : x ≤ s) (hl : -c ≤ x) :
    (max x 0)^3/s+(max (-x) 0)^3/c ≤
      if e < |x| then x^2 else max (e/s) (e/c)*x^2 := by
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    simp only [zero_pow (by decide : 3 ≠ 0), zero_div, add_zero]
    have h1 := signed_cube_scaled_cutoff x s e hs hx
    by_cases h2 : e < x
    · simpa [h2] using h1
    · simp only [if_neg h2] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hn : x ≤ 0 := le_of_not_ge h
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), abs_of_nonpos hn]
    simp only [zero_pow (by decide : 3 ≠ 0), zero_div, zero_add]
    have h1 := signed_cube_scaled_cutoff (-x) c e hc (by linarith)
    have hsq : (-x)^2=x^2 := by ring
    rw [hsq] at h1
    by_cases h2 : e < -x
    · simpa [h2] using h1
    · simp only [if_neg h2] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem signed_cube_cancellation_debit (P M β : ℝ) :
    P+M/β=(P-M)+(1+1/β)*M := by ring

theorem signed_cube_strict_debit (P M β : ℝ)
    (hM : 0 < M) (hβ : 0 < β) :
    P-M < P+M/β := by
  have h := div_pos hM hβ
  linarith

theorem signed_cube_saturated_threshold (τ κ ν : ℝ)
    (hk : 0 ≤ κ) (hn : 1/4 ≤ ν)
    (h : κ+(5/3)*ν+6*τ^2 ≤ 1/2) :
    τ < 1/8 := by
  by_contra! hh
  nlinarith [mul_nonneg (show 0 ≤ τ-1/8 by linarith)
    (show 0 ≤ τ+1/8 by linarith)]

theorem signed_cube_saturated_negative_cap (τ κ ν : ℝ)
    (hk : 0 ≤ κ)
    (h : κ+(5/3)*ν+6*τ^2 ≤ 1/2) :
    ν ≤ 3/10 := by
  nlinarith [sq_nonneg τ]

end Erdos552

#print axioms Erdos552.signed_cube_scaled_cutoff
#print axioms Erdos552.signed_cube_two_sides
#print axioms Erdos552.signed_cube_cancellation_debit
#print axioms Erdos552.signed_cube_strict_debit
#print axioms Erdos552.signed_cube_saturated_threshold
#print axioms Erdos552.signed_cube_saturated_negative_cap
