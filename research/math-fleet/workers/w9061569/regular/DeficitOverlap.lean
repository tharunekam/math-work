import Mathlib

namespace Erdos552

/-- The scalar gap in the weighted co-neighbor intersection bound. -/
theorem deficit_overlap_threshold_gap (m j : ℝ) :
    (m - j)^2 - m * (m - 2*j + 1) = j^2 - m := by
  ring

/-- At the square threshold, the limiting nonleave-pair proportion is zero. -/
theorem deficit_overlap_equal_threshold (m j q : ℝ)
    (hm : 0 < m) (hj : j^2 = m) (hq : 0 ≤ q)
    (h : (m-j)^2 ≤ m*(m-2*j+1-q)) : q = 0 := by
  have hg := deficit_overlap_threshold_gap m j
  by_contra hn
  have hp : 0 < q := lt_of_le_of_ne hq (Ne.symm hn)
  have hprod := mul_pos hm hp
  nlinarith

/-- Removing a positive mass of high-deficit vertices makes the square-threshold
    Cauchy budget strictly impossible. -/
theorem deficit_overlap_removed_mass (m j a : ℝ)
    (hm : j^2 = m) (hj : 2 ≤ j) (ha : 0 < a) :
    (m-j)^2 > (m-j*a)*(m-2*j+1) := by
  have hjp : 0 < j := by linarith
  have hj2 : 0 ≤ j-2 := by linarith
  have hnonneg := mul_nonneg hjp.le hj2
  have hc : 0 < m-2*j+1 := by nlinarith
  have hg := deficit_overlap_threshold_gap m j
  have hp : 0 < (j*a)*(m-2*j+1) := mul_pos (mul_pos hjp ha) hc
  nlinarith

end Erdos552

#print axioms Erdos552.deficit_overlap_threshold_gap
#print axioms Erdos552.deficit_overlap_equal_threshold
#print axioms Erdos552.deficit_overlap_removed_mass
