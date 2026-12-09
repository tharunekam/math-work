import Mathlib

namespace Fleet661

/-- The determinant penalty for a pair of nonparallel reflection axes. -/
theorem sparse_reflection_lagrange (a b c d : ℤ) :
    (a^2+b^2)*(c^2+d^2) = (a*d-b*c)^2+(a*c+b*d)^2 := by
  ring

/-- Removing a common same-sign factor costs a corresponding determinant factor. -/
theorem sparse_reflection_pair_bound (L h Q : ℝ)
    (hh : 0 < h) (hm : (L*h)^2 ≤ 4*Q*h) :
    L^2*h ≤ 4*Q := by
  by_contra hn
  have hp : 0 < (L^2*h - 4*Q)*h :=
    mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hh
  nlinarith only [hm, hp]

/-- Three noncollinear centers cannot all be equidistant to two distinct points.
The two equations are obtained by subtracting squared-distance equalities. -/
theorem sparse_reflection_center_rigidity (a b c d x y : ℝ)
    (hdet : a*d-b*c ≠ 0)
    (h1 : a*x+b*y=0) (h2 : c*x+d*y=0) : x=0 ∧ y=0 := by
  have hx : (a*d-b*c)*x=0 := by linear_combination d*h1-b*h2
  have hy : (a*d-b*c)*y=0 := by linear_combination a*h2-c*h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

end Fleet661
