import Mathlib

namespace Erdos552

/-- A high leave row of degree at least two consumes this budget. -/
theorem shifted_rank_bad_incidence (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 2 ≤ y + z) : y + z ≤ y * (y - 1) + 2 * z := by
  by_cases hsmall : y ≤ 1
  · have hcases : y = 0 ∨ y = 1 := by omega
    rcases hcases with h0 | h1
    · subst y
      simp at * <;> omega
    · subst y
      simp at * <;> omega
  · have hy2 : 0 ≤ y - 2 := by omega
    nlinarith [mul_nonneg hy hy2]

/-- The row-sum loss in deleting the singleton crossing support. -/
theorem shifted_rank_low_degree_loss (x : ℤ) (hx : 0 ≤ x) :
    -2 ≤ x^2 - 3*x := by
  by_cases hsmall : x ≤ 2
  · have hcases : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · subst x
      norm_num
    · subst x
      norm_num
    · subst x
      norm_num
  · have hx3 : 0 ≤ x - 3 := by omega
    nlinarith [mul_nonneg hx hx3]

/-- Scalar composition of the crossing and induced-subgraph edge budgets. -/
theorem shifted_rank_singleton_budget (D b e k u r c m : ℝ)
    (hu : 0 ≤ u) (hr : u ≤ r+1)
    (hc : c ≤ k*(k-1)+e+2*D*e)
    (hm : 2*m ≤ 2*k*(k-1)+2*c+2*e+2*b+u^2) :
    2*m ≤ 4*k*(k-1)+4*(D+1)*e+2*b+(r+1)^2 := by
  have hp : 0 ≤ (r+1-u)*(r+1+u) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The induced matching and edge bound give the finite rank inequality. -/
theorem shifted_rank_induced_matching_endgame (M t m E r : ℝ)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hMt : M ≤ 4*t) (hm : t^2 ≤ r*m) (hE : 2*m ≤ E) :
    M^2 ≤ 8*r*E := by
  have h1 : 0 ≤ (4*t-M)*(4*t+M) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ r*(E-2*m) := mul_nonneg hr (by linarith)
  nlinarith

end Erdos552

#print axioms Erdos552.shifted_rank_bad_incidence
#print axioms Erdos552.shifted_rank_low_degree_loss
#print axioms Erdos552.shifted_rank_singleton_budget
#print axioms Erdos552.shifted_rank_induced_matching_endgame
