import Mathlib.Tactic

namespace Erdos132.CircleOutlierArithmetic

/-- Arithmetic form of the large-difference-set alternative. -/
theorem many_ratios (m k h R c : ℝ) (sites : 2*k ≤ m) (outliers : 1 ≤ k)
    (large : 3*m ≤ 2*h)
    (allocation : (h-2*R-2*c)*(m-k+1) ≤ m^2+k*(k-1)) :
    m ≤ 4*R+4*c+6*(k-1) := by
  by_contra! impossible
  have strict : m+3*(k-1) < h-2*R-2*c := by linarith
  have pos : 0 < m-k+1 := by linarith
  have lower := mul_lt_mul_of_pos_right strict pos
  have cost := mul_nonneg (show 0 ≤ k-1 by linarith)
    (show 0 ≤ 2*m-4*k+3 by linarith)
  nlinarith

theorem few_missing (m k h R c t : ℝ) (sites : 2*k ≤ m) (outliers : 1 ≤ k)
    (small : 2*h ≤ 3*m) (rare : 4*(R+c) < m)
    (total : (m-2*R-2*c)*t ≤ (h+k)*(k-1)) : t ≤ 4*(k-1) := by
  by_contra! impossible
  have lower := mul_lt_mul_of_pos_left impossible
    (show 0 < m-2*R-2*c by linarith)
  have cost := mul_nonneg (show 0 ≤ k-1 by linarith)
    (show 0 ≤ 4*(m-2*R-2*c)-(h+k) by linarith)
  nlinarith

theorem new_frequent (m k F : ℝ) (sites : 2*k ≤ m) (outliers : 1 ≤ k) (positive : 0 ≤ F)
    (total : 2*F*(m-k+1) ≤ k*(k-1)) : 2*F ≤ k-1 := by
  by_contra! impossible
  have lower := mul_lt_mul_of_pos_right impossible (show 0 < k by linarith)
  have cost := mul_nonneg positive (show 0 ≤ m-2*k+1 by linarith)
  nlinarith

/-- A reflection axis has f fixed vertices on the regular host, so the
number of new spoke values destroyed upon deleting t vertices is at most
(t+f)/2. The signed-spoke polynomial provides the second inequality. -/
theorem spoke_loss (h R c F t J f : ℝ) (deleted : 2*(J-R-c-F) ≤ t+f)
    (host : h ≤ 4*J+4-2*f) : h ≤ 4*(R+c+F)+2*t+4 := by linarith

/-- Complete effective arithmetic for arbitrary m-site circular cores.
The finite geometric inputs are respectively the old-frequency allocation,
the total deficit inside a small host, and the new-spoke count. -/
theorem effective (m k h R c : ℝ) (sites : 2*k ≤ m) (outliers : 1 ≤ k)
    (allocation : (h-2*R-2*c)*(m-k+1) ≤ m^2+k*(k-1))
    (host : 2*h < 3*m → ∃t F : ℝ, h=m+t ∧ 0≤F ∧
      (m-2*R-2*c)*t ≤ (h+k)*(k-1) ∧ 2*F*(m-k+1) ≤ k*(k-1) ∧
      h ≤ 4*(R+c+F)+2*t+4) :
    m ≤ 4*R+6*k+4*c-2 := by
  by_cases plenty : 3*m ≤ 2*h
  · linarith [many_ratios m k h R c sites outliers plenty allocation]
  have small : 2*h < 3*m := lt_of_not_ge plenty
  obtain ⟨t,F,size,pos,deficit,pairs,spokes⟩ := host small
  by_cases enough : m ≤ 4*(R+c)
  · linarith
  have missing := few_missing m k h R c t sites outliers small.le (lt_of_not_ge enough) deficit
  have fresh := new_frequent m k F sites outliers pos pairs
  linarith

end Erdos132.CircleOutlierArithmetic
#print axioms Erdos132.CircleOutlierArithmetic.many_ratios
#print axioms Erdos132.CircleOutlierArithmetic.few_missing
#print axioms Erdos132.CircleOutlierArithmetic.new_frequent
#print axioms Erdos132.CircleOutlierArithmetic.spoke_loss
#print axioms Erdos132.CircleOutlierArithmetic.effective
