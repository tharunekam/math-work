import Mathlib

namespace Erdos552

/-- Integer rounding slack, including negative values of the difference. -/
theorem leave_triangle_integer_slack (a b : ℤ) :
    0 ≤ (b - a) * (b - a + 1) := by
  by_cases h : 0 ≤ b - a
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- The sharp bound for the diagonal correction. -/
theorem leave_triangle_diagonal_cap (s f : ℤ) :
    f * (2*s-1-f) ≤ s*(s-1) := by
  nlinarith only [leave_triangle_integer_slack s f]

/-- Exact polynomial simplification at the shifted order (cleared denominators). -/
theorem leave_triangle_shifted_identity (k s C N r e f : ℤ)
    (hC : 2*C = s*(s-1))
    (hN : N = k^2+(s-1)*k+1-C)
    (hr : r = s*k-C) :
    4*((k-1)*r+r^2-e*k^2-(2*s-1)*(k*r-e*k-f)-f^2
      +s*(s-1)*(N-1-k-e)) =
    s*(s-1)*(4*k*(s-1)-(s^2+3*s-2))
      +4*(s-e)*(k-s)*(k-s+1)+4*f*(2*s-1-f) := by
  rw [hN, hr]
  linear_combination (2*C - 4*k - s^2 + s + 2) * hC

end Erdos552

#print axioms Erdos552.leave_triangle_integer_slack
#print axioms Erdos552.leave_triangle_diagonal_cap
#print axioms Erdos552.leave_triangle_shifted_identity
