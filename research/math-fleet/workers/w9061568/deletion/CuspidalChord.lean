prelude
import Init.Grind.Ring.CommSolver

namespace FourPointLines.CuspidalChord

variable {K : Type} [Lean.Grind.CommRing K]

/-- The determinant of the center and two parametrized points on y = x³. -/
theorem residual_factor (a b x y : K) :
    (y^3 - b) * (x - a) - (x^3 - b) * (y - a) =
      (x - y) * ((a - x) * y^2 + x * (a - x) * y + a*x^2 - b) := by
  grind

/-- The discriminant in y of the residual chord relation. -/
theorem discriminant (a b x : K) :
    (x * (a - x))^2 - 4 * (a - x) * (a*x^2 - b) =
      (a - x) * (4*b - 3*a*x^2 - x^3) := by
  grind

def branchPolynomial (a b x : K) : K := x^3 + 3*a*x^2 - 4*b

/-- Values at the two candidate multiple roots and at the other branch factor. -/
theorem critical_values (a b : K) :
    branchPolynomial a b 0 = -4*b ∧
    branchPolynomial a b (-2*a) = 4*(a^3 - b) ∧
    branchPolynomial a b a = 4*(a^3 - b) := by
  unfold branchPolynomial
  exact ⟨by grind, by grind, by grind⟩

/-- The line forced by a root is the tangent with parameter −x/2. -/
theorem tangent_incidence (a b x t : K) (h : 2*t = -x) :
    branchPolynomial a b x = 4 * (3*t^2*a - 2*t^3 - b) := by
  unfold branchPolynomial
  grind

#print axioms residual_factor
#print axioms discriminant
#print axioms critical_values
#print axioms tangent_incidence

end FourPointLines.CuspidalChord
