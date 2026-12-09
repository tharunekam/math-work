import Mathlib

namespace W163.RectangularGibbs

/-- Elementary algebra underlying the sharp one-sided Gibbs factor. -/
theorem gainFactor (z y : ℝ) (hz : 1 ≤ z) (hyz : y * z ≤ 1) :
    1 + y * z^2 ≤ z * (1 + y) := by
  have h : 0 ≤ (z - 1) * (1 - y * z) :=
    mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hyz)
  calc
    1 + y * z^2 ≤ 1 + y * z^2 + (z - 1) * (1 - y * z) :=
      le_add_of_nonneg_right h
    _ = z * (1 + y) := by ring

/-- One of two global restrictions realizes the mean-rank gain. -/
theorem meanChoice (a u v q : ℝ) (h : u + v ≤ 2 * a - q) :
    u ≤ a - q / 2 ∨ v ≤ a - q / 2 := by
  by_contra hh
  push_neg at hh
  linarith [hh.1, hh.2]

/-- A sharp pair-gain bound survives averaging by choosing one whole side. -/
theorem globalChoice (x y z c : ℝ) (h : 2 * c * z ≤ x + y) :
    c * z ≤ x ∨ c * z ≤ y := by
  by_contra hh
  push_neg at hh
  nlinarith [hh.1, hh.2]

#print axioms gainFactor
#print axioms meanChoice
#print axioms globalChoice

end W163.RectangularGibbs
