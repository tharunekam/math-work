import Mathlib

namespace W57.ScaleFreeStrain

/-- Coefficient identity for the three triangular-lattice directions.
The off-diagonal variable b is scaled by sqrt 3, so this is purely polynomial. -/
theorem metric_frame_scaled (a b c : ℝ) :
    a^2 + ((a+3*c)/4+b/2)^2 + ((a+3*c)/4-b/2)^2 =
      3/8*((a+c)^2+2*(a^2+c^2))+b^2/2 := by
  ring

/-- Frame identity for squared metric strains of a symmetric 2x2 matrix. -/
theorem metric_frame (a b c s : ℝ) (hs : s^2=3) :
    a^2 + ((a+3*c)/4+s*b/2)^2 + ((a+3*c)/4-s*b/2)^2 =
      3/8*((a+c)^2+2*(a^2+2*b^2+c^2)) := by
  calc
    _ = 3/8*((a+c)^2+2*(a^2+c^2))+(s*b)^2/2 :=
      metric_frame_scaled a (s*b) c
    _ = _ := by rw [mul_pow, hs]; ring

/-- Coercivity of the three directional evaluations on symmetric matrices. -/
theorem metric_frame_bound (a b c s : ℝ) (hs : s^2=3) :
    a^2+2*b^2+c^2 ≤
      4/3*(a^2 + ((a+3*c)/4+s*b/2)^2 + ((a+3*c)/4-s*b/2)^2) := by
  rw [metric_frame a b c s hs]
  nlinarith [sq_nonneg (a+c)]

/-- The exact six-fan longitudinal cancellation in one Cartesian component.
The scalar coordinates of cyclic unit directions are x,y,y-x,-x,-y,x-y. -/
theorem fan_component_cancel (x y u0 u1 u2 u3 u4 u5 u6 : ℝ) :
    (y-x)*(u2-u1) + (-x)*(u3-u2) + (-y)*(u4-u3) +
      (x-y)*(u5-u4) + x*(u6-u5) + y*(u1-u6) =
    x*(u1-u0) + y*(u2-u0) + (y-x)*(u3-u0) +
      (-x)*(u4-u0) + (-y)*(u5-u0) + (x-y)*(u6-u0) := by
  ring

/-- Absorb a uniform quadratic error after rigidity and weighted summation.
The external geometric rigidity estimate and geometric face sums are not
formalized here; this theorem verifies only the final scalar interface. -/
theorem absorb_annulus (I O E : ℝ) (hI : 0 ≤ I) (hO : 0 ≤ O)
    (hE : E ≤ 1/2) (h : I-70*O ≤ E*(I+O)) :
    I ≤ 141*O := by
  have hprod := mul_le_mul_of_nonneg_right hE (add_nonneg hI hO)
  linarith

#print axioms metric_frame
#print axioms metric_frame_bound
#print axioms fan_component_cancel
#print axioms absorb_annulus

end W57.ScaleFreeStrain
