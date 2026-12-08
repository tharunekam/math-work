import PhysicalConicCoordinateSoundness
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ConicFrame
open Erdos132.RealRootCover (val)
open Erdos132.PlanarGram (Plane sqDist)

/-- Convert a single physical triangular frame to normalized Cartesian
coordinates, using the same isometry for both the seven pins and all five
additional points that appear in the original twelve-point problem. -/
theorem cartesian_metric (p : Nat → Plane) (s : ℝ) (U V : Nat → ℝ)
    (metric : ∀ i j,(U i-U j)^2+(U i-U j)*(V i-V j)+(V i-V j)^2=sqDist (p i) (p j)/s) :
    let X:=fun i=>U i+V i/2
    let Y:=fun i=>Real.sqrt 3*V i/2
    ∀ i j,(X i-X j)^2+(Y i-Y j)^2=sqDist (p i) (p j)/s := by
  intro i j
  have sq : (Real.sqrt 3)^2=3:=Real.sq_sqrt (by norm_num)
  dsimp only
  linear_combination metric i j + (V i-V j)^2/4*sq

theorem cartesian_pin (q a b u v : ℝ) (nonzero : q≠0) (px : a=3*q*u) (py : b=3*q*v) :
    u+v/2=(2*a+b)/(6*q) ∧ Real.sqrt 3*v/2=(Real.sqrt 3*b)/(6*q) := by
  have den : 6*q≠0:=mul_ne_zero (by norm_num) nonzero
  constructor
  · apply (eq_div_iff den).mpr
    linear_combination -2*px-py
  · apply (eq_div_iff den).mpr
    linear_combination -(Real.sqrt 3)*py

end Erdos132.ConicFrame
#print axioms Erdos132.ConicFrame.cartesian_metric
#print axioms Erdos132.ConicFrame.cartesian_pin
