module

public import Init

public section

namespace Erdos552.QuotientSpectrum

/-- The degree-five obstruction is positive throughout the range q ≥ 72.
The coefficients of its translate to t = q−72 are all positive. -/
theorem quintic_cutoff {q : Nat} (hq : 72 ≤ q) :
    380*q^4 + 2412*q^2 < 5*q^5 + 1609*q^3 + 1057*q + 544 := by
  let t := q - 72
  have shift : q = t + 72 := by omega
  have id : 5*q^5 + 1609*q^3 + 1057*q + 544 = 380*q^4 + 2412*q^2 +
      (5*t^5 + 1420*t^4 + 151369*t^3 + 7188012*t^2 + 129186337*t + 50651752) := by
    rw [shift]
    grind only
  omega

/-- Threshold for the fourth-degree rank inequality. -/
theorem rank_quartic_cutoff {q : Nat} (hq : 74 ≤ q) :
    68*q^3 + 367*q^2 < q^4 + 32*q + 1 := by
  let t := q - 74
  have shift : q = t + 74 := by omega
  have id : q^4 + 32*q + 1 = 68*q^3 + 367*q^2 +
      (t^4 + 228*t^3 + 17393*t^2 + 449508*t + 424021) := by
    rw [shift]
    grind only
  omega

/-- Threshold for the exterior-neighborhood fourth-degree inequality. -/
theorem exterior_quartic_cutoff {q : Nat} (hq : 72 ≤ q) :
    139*q^3 + 100*q^2 < 2*q^4 + 12*q + 16 := by
  let t := q - 72
  have shift : q = t + 72 := by omega
  have id : 2*q^4 + 12*q + 16 = 139*q^3 + 100*q^2 +
      (2*t^4 + 437*t^3 + 32084*t^2 + 809868*t + 1348720) := by
    rw [shift]
    grind only
  omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.quintic_cutoff
#print axioms Erdos552.QuotientSpectrum.rank_quartic_cutoff
#print axioms Erdos552.QuotientSpectrum.exterior_quartic_cutoff
