import Mathlib
import PlanarGram

namespace Erdos132.ThirdGradeTriangle

open Erdos132.PlanarGram

/-- The numerator of the squared distance to the first triangle pin, computed
from the two differences of squared spokes and the inverse doubled Gram matrix. -/
def numerator (r s t h b₀ b₁ b₂ : ℝ) : ℝ :=
  let U := r+h*(b₀-b₁)
  let V := s+h*(b₀-b₂)
  s*U^2-(r+s-t)*U*V+r*V^2

def den (r s t : ℝ) : ℝ := 4*r*s-(r+s-t)^2

/-- The physical four-site planar determinant gives the entire binary-profile
equation; no coordinate, rationality or lattice assumption is needed. -/
theorem observer_profile (p₀ p₁ p₂ x : Plane) {r s t l h b₀ b₁ b₂ : ℝ}
    (a : sqDist p₀ p₁ = r) (b : sqDist p₀ p₂ = s) (c : sqDist p₁ p₂ = t)
    (sp₀ : sqDist p₀ x = l+h*b₀) (sp₁ : sqDist p₁ x = l+h*b₁)
    (sp₂ : sqDist p₂ x = l+h*b₂) :
    den r s t * (l+h*b₀) = numerator r s t h b₀ b₁ b₂ := by
  have G := gram_eq_zero p₀ p₁ p₂ x
  rw [a,b,c,sp₀,sp₁,sp₂] at G
  dsimp [gramPolynomial] at G
  dsimp [den,numerator]
  linear_combination G/2

theorem lower_level (p₀ p₁ p₂ x : Plane) {r s t l h b₀ b₁ b₂ : ℝ}
    (noncollinear : den r s t ≠ 0)
    (a : sqDist p₀ p₁ = r) (b : sqDist p₀ p₂ = s) (c : sqDist p₁ p₂ = t)
    (sp₀ : sqDist p₀ x = l+h*b₀) (sp₁ : sqDist p₁ x = l+h*b₁)
    (sp₂ : sqDist p₂ x = l+h*b₂) :
    l = numerator r s t h b₀ b₁ b₂ / den r s t - h*b₀ := by
  apply eq_sub_iff_add_eq.mpr
  apply (eq_div_iff noncollinear).mpr
  rw [mul_comm]
  exact observer_profile p₀ p₁ p₂ x a b c sp₀ sp₁ sp₂

/-- After subtracting the common constant, each bit-profile quadratic has a
known factor h. The remaining affine function has integer coefficients for
the three normalized pin triangles. -/
theorem normalized_profile (p₀ p₁ p₂ x : Plane) {r s t l h b₀ b₁ b₂ : ℝ}
    (a : sqDist p₀ p₁ = r) (b : sqDist p₀ p₂ = s) (c : sqDist p₁ p₂ = t)
    (sp₀ : sqDist p₀ x = l+h*b₀) (sp₁ : sqDist p₁ x = l+h*b₁)
    (sp₂ : sqDist p₂ x = l+h*b₂) :
    den r s t*l-r*s*t =
       h*((2*s*r*(b₀-b₁)-(r+s-t)*(r*(b₀-b₂)+s*(b₀-b₁))+2*r*s*(b₀-b₂)-den r s t*b₀) +
         h*(s*(b₀-b₁)^2-(r+s-t)*(b₀-b₁)*(b₀-b₂)+r*(b₀-b₂)^2)) := by
  have G := observer_profile p₀ p₁ p₂ x a b c sp₀ sp₁ sp₂
  dsimp [den,numerator] at G ⊢
  linear_combination G

#print axioms observer_profile
#print axioms lower_level
#print axioms normalized_profile

end Erdos132.ThirdGradeTriangle
