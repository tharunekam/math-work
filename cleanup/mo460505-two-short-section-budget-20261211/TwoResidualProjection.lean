import Mathlib

namespace MO460505.TwoResidualProjection

/-- The two distinct residual charts carry at most twelve positive incidences. -/
theorem two_chart_excess (n4 n5 : ℤ)
    (h4 : 0 ≤ n4) (h5 : 0 ≤ n5)
    (hcap : 3*n4+5*n5 ≤ 12) : 2*n4+5*n5 ≤ 10 := by
  have h4max : n4 ≤ 4 := by omega
  have h5max : n5 ≤ 2 := by omega
  interval_cases n5 <;> interval_cases n4 <;> omega

/-- A single residual chart carries at most ten positive incidences. -/
theorem one_chart_excess (n4 n5 n6 n7 n8 : ℤ)
    (h4 : 0 ≤ n4) (h5 : 0 ≤ n5) (h6 : 0 ≤ n6)
    (h7 : 0 ≤ n7) (h8 : 0 ≤ n8)
    (hcap : 3*n4+5*n5+6*n6+7*n7+8*n8 ≤ 10) :
    2*n4+5*n5+9*n6+14*n7+20*n8 ≤ 20 := by
  have h4max : n4 ≤ 3 := by omega
  have h5max : n5 ≤ 2 := by omega
  have h6max : n6 ≤ 1 := by omega
  have h7max : n7 ≤ 1 := by omega
  have h8max : n8 ≤ 1 := by omega
  interval_cases n8 <;> interval_cases n7 <;> interval_cases n6 <;>
    interval_cases n5 <;> interval_cases n4 <;> omega

/-- Accounting for all 45 hosts saves one pair in the two-chart case. -/
theorem two_chart_pair_bound (n1 n2 n3 n4 n5 : ℤ)
    (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3)
    (h4 : 0 ≤ n4) (h5 : 0 ≤ n5)
    (htotal : n1+2*n2+3*n3+4*n4+5*n5 = 45)
    (hcap : 3*n4+5*n5 ≤ 12) :
    n2+3*n3+6*n4+10*n5 ≤ 54 := by
  have h4max : n4 ≤ 4 := by omega
  have h5max : n5 ≤ 2 := by omega
  interval_cases n5 <;> interval_cases n4 <;> omega

/-- Accounting for all 45 hosts saves one pair in the concentrated case. -/
theorem one_chart_pair_bound (n1 n2 n3 n4 n5 n6 n7 n8 : ℤ)
    (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) (h3 : 0 ≤ n3)
    (h4 : 0 ≤ n4) (h5 : 0 ≤ n5) (h6 : 0 ≤ n6)
    (h7 : 0 ≤ n7) (h8 : 0 ≤ n8)
    (htotal : n1+2*n2+3*n3+4*n4+5*n5+6*n6+7*n7+8*n8 = 45)
    (hcap : 3*n4+5*n5+6*n6+7*n7+8*n8 ≤ 10) :
    n2+3*n3+6*n4+10*n5+15*n6+21*n7+28*n8 ≤ 64 := by
  have h4max : n4 ≤ 3 := by omega
  have h5max : n5 ≤ 2 := by omega
  have h6max : n6 ≤ 1 := by omega
  have h7max : n7 ≤ 1 := by omega
  have h8max : n8 ≤ 1 := by omega
  interval_cases n8 <;> interval_cases n7 <;> interval_cases n6 <;>
    interval_cases n5 <;> interval_cases n4 <;> omega

end MO460505.TwoResidualProjection

#print axioms MO460505.TwoResidualProjection.two_chart_excess
#print axioms MO460505.TwoResidualProjection.one_chart_excess
#print axioms MO460505.TwoResidualProjection.two_chart_pair_bound
#print axioms MO460505.TwoResidualProjection.one_chart_pair_bound
