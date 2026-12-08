import Mathlib

namespace Erdos552

theorem diagonal_rank_polynomial_square_ne_X {K : Type*} [Field K]
    (q : Polynomial K) : q ^ 2 ≠ Polynomial.X := by
  intro h
  have hq : q ≠ 0 := by
    intro h0
    have hx : (Polynomial.X : Polynomial K) = 0 := by
      simpa [h0] using h.symm
    exact Polynomial.X_ne_zero hx
  have hd := congrArg Polynomial.natDegree h
  rw [pow_two, Polynomial.natDegree_mul hq hq, Polynomial.natDegree_X] at hd
  omega

theorem diagonal_rank_quadratic_coefficients_impossible {K : Type*} [Field K]
    (a b c : K) (h4 : c * c = 0)
    (h2 : b * b + 2 * a * c = 0) (h1 : 2 * a * b = 1) : False := by
  have hc : c = 0 := by
    rcases mul_eq_zero.mp h4 with h | h <;> exact h
  have hbb : b * b = 0 := by simpa [hc] using h2
  have hb : b = 0 := by
    rcases mul_eq_zero.mp hbb with h | h <;> exact h
  simpa [hb] using h1

end Erdos552

#print axioms Erdos552.diagonal_rank_polynomial_square_ne_X
#print axioms Erdos552.diagonal_rank_quadratic_coefficients_impossible
