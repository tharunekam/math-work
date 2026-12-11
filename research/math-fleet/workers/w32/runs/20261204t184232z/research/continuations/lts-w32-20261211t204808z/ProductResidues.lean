import Mathlib

namespace Fleet661

/-- Actual Cartesian mixed squared norm in opposite Gaussian ideals. -/
theorem productResidue_norm_expansion (a b x y u v : ℤ) :
    ((a*x-b*y)-(a*u+b*v))^2+((a*y+b*x)-(a*v-b*u))^2 =
      (a^2+b^2)*(x^2+y^2+u^2+v^2)-
      2*((a^2-b^2)*(x*u+y*v)-2*a*b*(y*u-x*v)) := by
  ring

/-- Coordinates of the explicit conjugate-ideal divisibility witness. -/
theorem productResidue_congruence_coordinates (a b t x y : ℤ) :
    (a^2+b^2)*t-((a^2-b^2)*x-2*a*b*y) =
      a*(a*t-a*x+b*y)+b*(b*t+a*y+b*x) ∧
    (a^2-b^2)*y+2*a*b*x =
      a*(b*t+a*y+b*x)-b*(a*t-a*x+b*y) := by
  constructor <;> ring

/-- A sum and product recover an unordered integer norm pair. -/
theorem productResidue_sum_product (r s r' s' : ℤ)
    (hs : r+s=r'+s') (hp : r*s=r'*s') :
    (r=r' ∧ s=s') ∨ (r=s' ∧ s=r') := by
  have hz : (r-r')*(r-s')=0 := by
    linear_combination r*hs-hp
  rcases mul_eq_zero.mp hz with hz | hz
  · left
    constructor <;> omega
  · right
    constructor <;> omega

/-- Nonzero quotient norm gives the ideal's Euclidean spacing. -/
theorem productResidue_spacing (a b u v : ℤ) (h : 1≤u^2+v^2) :
    a^2+b^2 ≤ (a*u+b*v)^2+(a*v-b*u)^2 := by
  calc
    a^2+b^2 = (a^2+b^2)*1 := by ring
    _ ≤ (a^2+b^2)*(u^2+v^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Equality of the three homogeneous quadratic coefficients recovers the cell data. -/
theorem productResidue_coeff_decode (L L' x x' y y' : ℤ)
    (ha : L+2*x=L'+2*x') (hb : L-2*x=L'-2*x')
    (hc : -4*y= -4*y') : L=L' ∧ x=x' ∧ y=y' := by
  omega

/-- The real-product branch scales the whole attained label. -/
theorem productResidue_central_scale (L x a b : ℤ) :
    L*(a^2+b^2)+2*x*(a^2+b^2)=(L+2*x)*(a^2+b^2) := by
  ring

end Fleet661
