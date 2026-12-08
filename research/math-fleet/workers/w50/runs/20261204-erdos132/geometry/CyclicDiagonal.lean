import Mathlib

namespace Erdos132.CyclicDiagonal

theorem chord_law (x y : ℝ) : Real.sin (x+y)^2 =
    Real.sin x^2+Real.sin y^2+2*Real.sin x*Real.sin y*Real.cos (x+y) := by
  rw [Real.sin_add, Real.cos_add]
  linear_combination (Real.sin x)^2*(Real.sin_sq_add_cos_sq y) +
    (Real.sin y)^2*(Real.sin_sq_add_cos_sq x)

theorem half_angle_ptolemy (x y z : ℝ) :
    Real.sin (x+y)*Real.sin (y+z) =
    Real.sin x*Real.sin z+Real.sin y*Real.sin (x+y+z) := by
  simp only [Real.sin_add, Real.cos_add]
  linear_combination Real.sin x * Real.sin z * (Real.sin_sq_add_cos_sq y)

theorem ratio_from_cosines {a b c d e f t : ℝ} (he : 0 < e)
    (left : e^2=a^2+b^2+2*a*b*t) (right : e^2=c^2+d^2-2*c*d*t)
    (ptolemy : e*f=a*c+b*d) : e*(a*b+c*d)=f*(a*d+b*c) := by
  have sq : e^2*(a*b+c*d)=(a*c+b*d)*(a*d+b*c) := by
    linear_combination c*d*left + a*b*right
  rw [← ptolemy] at sq
  have h : e*(e*(a*b+c*d)-f*(a*d+b*c))=0 := by linear_combination sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt he))

/-- The four arguments are the consecutive half central angles on a unit circle.
All chord lengths are divided by the common factor two. -/
theorem physical_ratio {x y z w : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) (hw : 0<w)
    (cycle : x+y+z+w=Real.pi) :
    Real.sin (x+y)*(Real.sin x*Real.sin y+Real.sin z*Real.sin w)=
    Real.sin (y+z)*(Real.sin x*Real.sin w+Real.sin y*Real.sin z) := by
  have epos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0<x+y) (by linarith : x+y<Real.pi)
  have opp : z+w=Real.pi-(x+y) := by linarith
  have last : w=Real.pi-(x+y+z) := by linarith
  have rhs := chord_law z w
  rw [opp, Real.sin_pi_sub, Real.cos_pi_sub] at rhs
  apply ratio_from_cosines (t := Real.cos (x+y)) epos (chord_law x y)
  · linear_combination rhs
  · rw [last, Real.sin_pi_sub]
    exact half_angle_ptolemy x y z

theorem diagonal_comparison {a b c d e f : ℝ}
    (ratio : e*(a*b+c*d)=f*(a*d+b*c)) :
    (e-f)*(a*b+c*d)=f*((a-c)*(d-b)) := by linear_combination ratio

#print axioms chord_law
#print axioms half_angle_ptolemy
#print axioms ratio_from_cosines
#print axioms physical_ratio
#print axioms diagonal_comparison
end Erdos132.CyclicDiagonal
