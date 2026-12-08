import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.ConicSpokes

/-- Numerators in the triangular basis attached to an equilateral triangle. -/
def normForm {R : Type} [CommRing R] (x y : R) : R := x^2+x*y+y^2

theorem observer_coordinates (q x y a b c : ℝ) (qne : q≠0)
    (base : normForm x y=9*q*a)
    (right : normForm (x-3*q) y=9*q*b)
    (upper : normForm x (y-3*q)=9*q*c) :
    x=q+a-2*b+c ∧ y=q+a+b-2*c := by
  unfold normForm at base right upper
  constructor
  · apply (mul_left_cancel₀ qne : q*x=q*(q+a-2*b+c) → _)
    linear_combination (base-2*right+upper)/9
  · apply (mul_left_cancel₀ qne : q*y=q*(q+a+b-2*c) → _)
    linear_combination (base+right-2*upper)/9

theorem observer_pin (q x y px py a l h : ℝ)
    (base : normForm x y=9*q*a) (radius : normForm px py=9*q*l)
    (spoke : normForm (x-px) (y-py)=9*q*h) :
    9*q*(l+a-h)-x*(2*px+py)-y*(px+2*py)=0 := by
  unfold normForm at *
  linear_combination spoke-base-radius

theorem quadratic_spoke (x₀ x₁ y₀ y₁ a₀ a₁ q z : ℝ)
    (circle : normForm (x₀+x₁*z) (y₀+y₁*z)=9*q*(a₀+a₁*z)) :
    (normForm x₀ y₀-9*q*a₀)+
      ((2*x₀*x₁+x₀*y₁+y₀*x₁+2*y₀*y₁)-9*q*a₁)*z+normForm x₁ y₁*z^2=0 := by
  unfold normForm at *
  linear_combination circle

theorem linear_spoke (x₀ x₁ y₀ y₁ h₀ h₁ a₀ a₁ q px py l z : ℝ)
    (equation : 9*q*(l+(a₀+a₁*z)-(h₀+h₁*z))-
      (x₀+x₁*z)*(2*px+py)-(y₀+y₁*z)*(px+2*py)=0) :
    (9*q*(l+a₀-h₀)-x₀*(2*px+py)-y₀*(px+2*py))+
      (9*q*(a₁-h₁)-x₁*(2*px+py)-y₁*(px+2*py))*z=0 := by
  linear_combination equation

/-- Eliminating one single shared sixth squared radius from all measured
observer constraints works even if a linear coefficient happens to vanish. -/
theorem quadratic_linear (c₀ c₁ c₂ a b z : ℝ)
    (conic : c₀+c₁*z+c₂*z^2=0) (line : b+a*z=0) :
    c₀*a^2-c₁*a*b+c₂*b^2=0 := by
  linear_combination a^2*conic+(c₂*(b-a*z)-c₁*a)*line

theorem two_lines (a b c d z : ℝ) (left : b+a*z=0) (right : d+c*z=0) :
    a*d-c*b=0 := by linear_combination a*right-c*left

end Erdos132.ConicSpokes
#print axioms Erdos132.ConicSpokes.observer_coordinates
#print axioms Erdos132.ConicSpokes.observer_pin
#print axioms Erdos132.ConicSpokes.quadratic_spoke
#print axioms Erdos132.ConicSpokes.linear_spoke
#print axioms Erdos132.ConicSpokes.quadratic_linear
#print axioms Erdos132.ConicSpokes.two_lines
