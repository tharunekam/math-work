import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos132.SeparatedShell

/-- Two possible starting points of a displacement of length r differ by (x,y)
in coordinates along and perpendicular to the displacement. The two diagonals
of the resulting parallelogram have length at most D. -/
theorem covariogram_box {x y r D : ℝ} (hD : 0 ≤ D)
    (hplus : (x+r)^2 + y^2 ≤ D^2) (hminus : (x-r)^2 + y^2 ≤ D^2) :
    x ≤ D-r ∧ -(D-r) ≤ x ∧ x^2+y^2 ≤ D^2-r^2 := by
  constructor
  · by_contra! h
    have : 0 < (x+r-D)*(x+r+D) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg y]
  constructor
  · by_contra! h
    have : 0 < (r-x-D)*(r-x+D) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg y]
  · nlinarith [hplus, hminus]

end Erdos132.SeparatedShell

#print axioms Erdos132.SeparatedShell.covariogram_box
