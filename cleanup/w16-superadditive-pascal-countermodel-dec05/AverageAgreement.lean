import Mathlib

namespace W16AverageAgreement

/-- Signed degree cancellation: the omitted rows, not all degree magnitudes,
    control the positive contribution of the first-order term. -/
theorem signed_degree_term (q b B : ℝ) (hb : |b| ≤ B) :
    -2*q*(q-b) ≤ 2*|q| * B := by
  have hqb : q*b ≤ |q| * B := by
    calc
      q*b ≤ |q * b| := le_abs_self _
      _ = |q| * |b| := abs_mul _ _
      _ ≤ |q| * B := mul_le_mul_of_nonneg_left hb (abs_nonneg q)
  nlinarith only [hqb, sq_nonneg q]

/-- Uniform quadratic control of the signed pair term. -/
theorem signed_pair_square (s u v a : ℝ) (ha : a = 1 ∨ a = -1) :
    (s-a*(u+v))^2 ≤ 2*s^2+4*u^2+4*v^2 := by
  rcases ha with h | h
  · rw [h]
    nlinarith only [sq_nonneg (s+u+v), sq_nonneg (u-v)]
  · rw [h]
    nlinarith only [sq_nonneg (s-u-v), sq_nonneg (u-v)]

end W16AverageAgreement

#print axioms W16AverageAgreement.signed_degree_term
#print axioms W16AverageAgreement.signed_pair_square
