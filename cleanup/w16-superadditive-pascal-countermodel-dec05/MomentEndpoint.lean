import Mathlib.Tactic

namespace RamseyMomentEndpoint

/-- A geometric sequence has its minimum over a finite initial interval at an endpoint. -/
theorem pow_ge_endpoint (r : ℝ) (hr : 0 ≤ r) (q Q : ℕ) (hq : q ≤ Q) :
    min 1 (r ^ Q) ≤ r ^ q := by
  by_cases h : r ≤ 1
  · have hb : ∀ d : ℕ, r ^ d ≤ 1 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ]
        calc
          r ^ d * r ≤ 1 * r := mul_le_mul_of_nonneg_right ih hr
          _ ≤ 1 := by simpa only [one_mul] using h
    have hp : r ^ Q ≤ r ^ q := by
      calc
        r ^ Q = r ^ (q + (Q - q)) := congrArg (fun d : ℕ => r ^ d) (by omega)
        _ = r ^ q * r ^ (Q - q) := pow_add _ _ _
        _ ≤ r ^ q * 1 := mul_le_mul_of_nonneg_left (hb _) (pow_nonneg hr _)
        _ = r ^ q := mul_one _
    exact (min_le_right _ _).trans hp
  · have hb : ∀ d : ℕ, 1 ≤ r ^ d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ]
        calc
          1 = 1 * 1 := (one_mul _).symm
          _ ≤ r ^ d * 1 := mul_le_mul_of_nonneg_right ih (by norm_num)
          _ ≤ r ^ d * r := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) (pow_nonneg hr _)
    exact (min_le_left _ _).trans (hb q)

/-- Three exact endpoint tests suffice for the stronger normalized moment inequality
at every nonnegative integer exponent. This is an abstract numerical criterion. -/
theorem all_moments_of_endpoints (N A C r : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (Q : ℕ) (hzero : N ≤ C / 2)
    (hlast : N ≤ C / 2 * r ^ Q) (hcut : N ≤ (2 : ℝ) ^ (Q + 1) * A) :
    ∀ q : ℕ, N ≤ (2 : ℝ) ^ q * A + C / 2 * r ^ q := by
  intro q
  by_cases hq : q ≤ Q
  · have hmin : N ≤ C / 2 * min 1 (r ^ Q) := by
      by_cases h : r ^ Q ≤ 1
      · simpa only [min_eq_right h] using hlast
      · rw [min_eq_left (le_of_lt (lt_of_not_ge h)), mul_one]
        exact hzero
    have ht := hmin.trans (mul_le_mul_of_nonneg_left
      (pow_ge_endpoint r hr q Q hq) (div_nonneg hC (by norm_num)))
    exact ht.trans (le_add_of_nonneg_left (by positivity))
  · have hb : ∀ d : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ]
        linarith
    have hp : (2 : ℝ) ^ (Q + 1) ≤ (2 : ℝ) ^ q := by
      calc
        (2 : ℝ) ^ (Q + 1) = (2 : ℝ) ^ (Q + 1) * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ (Q + 1) * (2 : ℝ) ^ (q - (Q + 1)) :=
          mul_le_mul_of_nonneg_left (hb _) (by positivity)
        _ = (2 : ℝ) ^ q := by rw [← pow_add, show Q + 1 + (q - (Q + 1)) = q by omega]
    exact (hcut.trans (mul_le_mul_of_nonneg_right hp hA)).trans
      (le_add_of_nonneg_right (by positivity))

#print axioms pow_ge_endpoint
#print axioms all_moments_of_endpoints

end RamseyMomentEndpoint
