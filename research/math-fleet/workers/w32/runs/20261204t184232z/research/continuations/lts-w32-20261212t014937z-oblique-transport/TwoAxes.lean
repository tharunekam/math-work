import FormalConjectures.ErdosProblems.«661»

namespace Fleet661ScopedTwoAxes

/-- Exact orthogonal decomposition without introducing denominators. -/
theorem orthogonalDecomposition (a b x y s t : ℝ) :
    (a^2+b^2)*((x+s*a-t*b)^2+(y+s*b+t*a)^2) =
    (a*x+b*y+s*(a^2+b^2))^2+(-b*x+a*y+t*(a^2+b^2))^2 := by
  ring

/-- After separating rational denominators, a square equality factors. -/
theorem shiftedSquareCollision (a s t : ℝ)
    (h : (a+s)^2=(a+t)^2) : s=t ∨ s+t= -2*a := by
  have hf : (s-t)*(2*a+s+t)=0 := by
    linear_combination h
  rcases mul_eq_zero.mp hf with hst | hst
  · left
    linarith
  · right
    linarith

/-- A rational denominator separation reduces a small integer to zero. -/
theorem smallInteger (a : ℤ) (h : |a| < 1) : a=0 := by
  have h' := abs_lt.mp h
  omega

end Fleet661ScopedTwoAxes
