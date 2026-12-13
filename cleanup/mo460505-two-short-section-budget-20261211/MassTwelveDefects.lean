import Mathlib

namespace MO460505.MassTwelveDefects

theorem plane_double_congruence (x n6 : ℤ)
    (h : 18*n6 = 36+6*x) : x % 3 = 0 := by omega

theorem reduced_double_bound (x r n6 : ℤ)
    (hr : 3 ≤ r) (h : 2*r ≤ 12-x)
    (hplane : r = 3 → 18*n6 = 36+6*x)
    (h6 : x ≠ 6) : x ≤ 4 := by
  by_contra! hx
  have h3 : r = 3 := by omega
  have hm := plane_double_congruence x n6 (hplane h3)
  omega

theorem small_residual_distribution (n3 n6 : ℤ)
    (h3 : 0 ≤ n3) (h6 : 0 ≤ n6)
    (h : 3*n3+6*n6 = 6) :
    (n3 = 2 ∧ n6 = 0) ∨ (n3 = 0 ∧ n6 = 1) := by omega

theorem nontripled_boundary (n3 n6 : ℤ)
    (h3 : 0 ≤ n3 ∧ n3 ≤ 1) (h6 : n6 = 0)
    (h : 3*n3+6*n6 = 6) : False := by omega

theorem pure_defect_zero (e f : ℤ)
    (he : e % 3 = 0) (hf : f % 3 = 0)
    (h : 0 ≤ f-e ∧ f-e ≤ 2) : f = e := by omega

end MO460505.MassTwelveDefects

#print axioms MO460505.MassTwelveDefects.plane_double_congruence
#print axioms MO460505.MassTwelveDefects.reduced_double_bound
#print axioms MO460505.MassTwelveDefects.small_residual_distribution
#print axioms MO460505.MassTwelveDefects.nontripled_boundary
#print axioms MO460505.MassTwelveDefects.pure_defect_zero
