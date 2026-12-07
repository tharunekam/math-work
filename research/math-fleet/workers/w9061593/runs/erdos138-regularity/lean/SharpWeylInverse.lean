import CubicInverseCore

namespace E138Regularity.Higher

/-- Two close hits in one progression amplify a short rational relation
without another wrap once its accumulated residual stays below one half. -/
theorem far_hits_multiply_without_wrap (k : ℕ) (a b : ℤ) (theta eps : ℝ)
    (short : |(k : ℝ) * (theta - (a : ℝ))| < 1/2)
    (far : |(k : ℝ) * theta - (b : ℝ)| ≤ eps) (small : eps < 1/2) :
    b = (k : ℤ) * a ∧ (k : ℝ) * |theta - (a : ℝ)| ≤ eps := by
  obtain ⟨x1,x2⟩ := abs_lt.mp short
  obtain ⟨y1,y2⟩ := abs_le.mp far
  have lo : -(1 : ℝ) < (b : ℝ) - (k : ℝ) * (a : ℝ) := by nlinarith
  have hi : (b : ℝ) - (k : ℝ) * (a : ℝ) < 1 := by nlinarith
  have ilo : -(1 : ℤ) < b - (k : ℤ) * a := by exact_mod_cast lo
  have ihi : b - (k : ℤ) * a < 1 := by exact_mod_cast hi
  have z : b = (k : ℤ) * a := by omega
  refine ⟨z, ?_⟩
  have eqn : (b : ℝ) = (k : ℝ) * (a : ℝ) := by exact_mod_cast z
  rw [eqn, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at far
  exact far

/-- Incomplete quadratic differencing is insensitive to the lower linear
coefficient in the frequency of the geometric progression. -/
theorem quadratic_difference_frequency {K : Type*} [CommRing K] (A B C h n : K) :
    (A*(n+h)^2+B*(n+h)+C) - (A*n^2+B*n+C) =
      (2*A*h)*n + (A*h^2+B*h) := by ring

/-- The leading coefficient of the quadratic derivative of a cubic is
linear in the shift, permitting all large derivatives to share a denominator. -/
theorem cubic_difference_leading {K : Type*} [CommRing K] (A B C D h n : K) :
    (A*(n+h)^3+B*(n+h)^2+C*(n+h)+D) - (A*n^3+B*n^2+C*n+D) =
      (3*A*h)*n^2 + (3*A*h^2+2*B*h)*n + (A*h^3+B*h^2+C*h) := by ring

end E138Regularity.Higher
