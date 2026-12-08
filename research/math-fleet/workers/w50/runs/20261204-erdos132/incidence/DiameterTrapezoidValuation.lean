import Mathlib

namespace Erdos132.DiameterTrapezoidValuation

/-- In an isosceles trapezoid of bases p,q and height h, the squared
diagonal exceeds the squared leg by p*q. -/
theorem diagonal_leg (p q h : ℝ) :
    h^2+((p+q)/2)^2=(h^2+((p-q)/2)^2)+p*q := by ring

/-- Scalar product of equally oriented diagonals. -/
theorem diagonal_dot (p q h : ℝ) :
    h^2-((p+q)/2)^2=(h^2+((p-q)/2)^2)-(p^2+q^2)/2 := by ring

/-- The three-vector Gram determinant in two real dimensions. -/
theorem rank_two_gram (x y u v r s : ℝ) :
    (x^2+y^2)*(u^2+v^2)*(r^2+s^2)+
      2*(x*u+y*v)*(x*r+y*s)*(u*r+v*s)-
      (x^2+y^2)*(u*r+v*s)^2-
      (u^2+v^2)*(x*r+y*s)^2-
      (r^2+s^2)*(x*u+y*v)^2=0 := by ring

theorem unit_gram (x y u v r s : ℝ)
    (hx : x^2+y^2=1) (hu : u^2+v^2=1) (hr : r^2+s^2=1) :
    1+2*(x*u+y*v)*(x*r+y*s)*(u*r+v*s)-
      (x*u+y*v)^2-(x*r+y*s)^2-(u*r+v*s)^2=0 := by
  have h := rank_two_gram x y u v r s
  rw [hx,hu,hr] at h
  nlinarith

/-- Rational scalar product after dividing by the squared diameter.
B=2^b and C=2^(a-b), where a>b. Cross-multiplication avoids division. -/
theorem dot_fraction_identity (B C : ℚ) :
    (2*B^2*C^2-C^2-1)*(B^2*C)=
      (2*B^2*C^2-C^2-1)*(B^2*C+1)-
      (2*B^2*C^2-C^2-1) := by ring

theorem normalized_dot_fraction (B C : ℚ) (hB : B≠0) (hC : C≠0)
    (hden : B^2*C+1≠0) :
    (1-((B*C)⁻¹^2+B⁻¹^2)/2)/(1+(B^2*C)⁻¹)=
      (2*B^2*C^2-C^2-1)/(2*C*(B^2*C+1)) := by
  have hBC : B^2*C≠0 := mul_ne_zero (pow_ne_zero _ hB) hC
  have hh : 1+(B^2*C)⁻¹≠0 := by
    intro hz
    apply hden
    field_simp [hBC] at hz
    nlinarith
  field_simp [hB,hC,hBC,hden,hh]
  <;> ring

/-- Odd sum of the exponents implies a nonzero odd difference. -/
theorem negative_even_dot_grade (a b : ℤ) (hab : b<a)
    (hodd : (a+b)%2=1) :
    a+b-2*a-1≤ -2 ∧ (a+b-2*a-1)%2=0 := by omega

/-- In the Gram determinant for three unit vectors with rational dot
products of strictly negative EVEN dyadic grades, one of the four
nonconstant terms is uniquely lowest. This contradicts valuation
cancellation. The constant's grade is zero. -/
theorem unique_minimum (x y z : ℤ)
    (hx : x≤ -2) (hy : y≤ -2) (hz : z≤ -2)
    (ex : x%2=0) (ey : y%2=0) (ez : z%2=0) :
    (1+x+y+z<0 ∧ 1+x+y+z<2*x ∧ 1+x+y+z<2*y ∧ 1+x+y+z<2*z) ∨
    (2*x<0 ∧ 2*x<1+x+y+z ∧ 2*x<2*y ∧ 2*x<2*z) ∨
    (2*y<0 ∧ 2*y<1+x+y+z ∧ 2*y<2*x ∧ 2*y<2*z) ∨
    (2*z<0 ∧ 2*z<1+x+y+z ∧ 2*z<2*x ∧ 2*z<2*y) := by omega

/-- Finite cardinality after excluding three doubled fibers. -/
theorem matching_fiber_bound (n occupied doubled : ℕ)
    (hn : n=occupied+doubled) (hocc : occupied≤9) (hd : doubled≤2) :
    n≤11 := by omega

end Erdos132.DiameterTrapezoidValuation
#print axioms Erdos132.DiameterTrapezoidValuation.diagonal_leg
#print axioms Erdos132.DiameterTrapezoidValuation.diagonal_dot
#print axioms Erdos132.DiameterTrapezoidValuation.rank_two_gram
#print axioms Erdos132.DiameterTrapezoidValuation.unit_gram
#print axioms Erdos132.DiameterTrapezoidValuation.dot_fraction_identity
#print axioms Erdos132.DiameterTrapezoidValuation.normalized_dot_fraction
#print axioms Erdos132.DiameterTrapezoidValuation.negative_even_dot_grade
#print axioms Erdos132.DiameterTrapezoidValuation.unique_minimum
#print axioms Erdos132.DiameterTrapezoidValuation.matching_fiber_bound
