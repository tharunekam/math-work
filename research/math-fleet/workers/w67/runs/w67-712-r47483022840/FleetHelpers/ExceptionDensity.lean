import Mathlib.Tactic

namespace FleetHelpers.ExceptionDensity

/-- A tangent-line consequence of the fork count and fourteen-point sampling.
The inputs are limiting densities of ordinary triples, blank pairs and missing nonfork triples. -/
theorem positive_gap (ordinary blank exceptional : ℝ)
    (density : (5 : ℝ) / 9 ≤ ordinary)
    (forks : ordinary + exceptional + (3 : ℝ) / 4 * (1 - blank)^2 ≤ 1)
    (sample : 91 * blank ≤ 14 + 4368 * exceptional) :
    (134 : ℝ) / 82719 ≤ exceptional := by
  have tangent : 6 * ((10 : ℝ) / 13) * (1 - blank) -
      3 * ((10 : ℝ) / 13)^2 + 4 * exceptional ≤ (16 : ℝ) / 9 := by
    nlinarith only [density, forks, sq_nonneg ((1 - blank) - (10 : ℝ) / 13)]
  linarith only [tangent, sample]

theorem at_least_one_in_618 (ordinary blank exceptional : ℝ)
    (density : (5 : ℝ) / 9 ≤ ordinary)
    (forks : ordinary + exceptional + (3 : ℝ) / 4 * (1 - blank)^2 ≤ 1)
    (sample : 91 * blank ≤ 14 + 4368 * exceptional) :
    (1 : ℝ) / 618 < exceptional := by
  have h := positive_gap ordinary blank exceptional density forks sample
  linarith

end FleetHelpers.ExceptionDensity

#print axioms FleetHelpers.ExceptionDensity.positive_gap
#print axioms FleetHelpers.ExceptionDensity.at_least_one_in_618
