import Mathlib

namespace MO460505.TwoResidualProjection

/-- The two distinct residual charts carry at most twelve positive incidences. -/
theorem two_chart_excess (n4 n5 : ℤ)
    (h4 : 0 ≤ n4) (h5 : 0 ≤ n5)
    (hcap : 3*n4+5*n5 ≤ 12) : 2*n4+5*n5 ≤ 10 := by omega

/-- A single residual chart carries at most ten positive incidences. -/
theorem one_chart_excess (n4 n5 n6 n7 n8 : ℤ)
    (h4 : 0 ≤ n4) (h5 : 0 ≤ n5) (h6 : 0 ≤ n6)
    (h7 : 0 ≤ n7) (h8 : 0 ≤ n8)
    (hcap : 3*n4+5*n5+6*n6+7*n7+8*n8 ≤ 10) :
    2*n4+5*n5+9*n6+14*n7+20*n8 ≤ 20 := by
  by_cases h : 0 < n8
  · omega
  by_cases h' : 0 < n7
  · omega
  by_cases h'' : 0 < n6
  · omega
  omega

end MO460505.TwoResidualProjection

#print axioms MO460505.TwoResidualProjection.two_chart_excess
#print axioms MO460505.TwoResidualProjection.one_chart_excess
