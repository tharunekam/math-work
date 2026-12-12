import Mathlib

open scoped BigOperators

namespace FleetHelpers.OccupancyUniformIncidence

/-- Pointwise intersection-moment inequality for an intersecting family. -/
theorem intersection_moment (z j : ℚ) (hz : 1 ≤ z) (hj : z ≤ j) :
    z * (z - 1) ≤ j * (z - 1) := by
  exact mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hz)

/-- Sum the intersection inequality over ordered label pairs. -/
theorem intersection_moment_sum {α : Type*} (A : Finset α)
    (z : α → ℚ) (j : ℚ)
    (hz : ∀ a ∈ A, 1 ≤ z a) (hj : ∀ a ∈ A, z a ≤ j) :
    (∑ a ∈ A, z a * (z a - 1)) ≤ ∑ a ∈ A, j * (z a - 1) := by
  exact Finset.sum_le_sum (fun a ha => intersection_moment (z a) j (hz a ha) (hj a ha))

/-- The cleared second-moment obstruction factors exactly. -/
theorem incidence_factor (j t : ℚ) :
    (t - 1) * (j * j - t) - j * (j - 1) * (j - 1) =
      (t - j) * (j * j - j + 1 - t) := by ring

/-- Uniform support rank j forces at most j^2-j+1 coordinates once the
    cleared moment budget has been established. -/
theorem uniform_support_budget (j t : ℚ) (_hj : 2 ≤ j) (_ht : j ≤ t)
    (h : j * (j - 1) * (j - 1) ≤ (t - 1) * (j * j - t)) :
    t ≤ j * j - j + 1 := by
  have hp : 0 ≤ (t - j) * (j * j - j + 1 - t) := by
    rw [← incidence_factor]
    exact sub_nonneg.mpr h
  by_contra hn
  have hn' : j * j - j + 1 < t := lt_of_not_ge hn
  have hbase : j ≤ j * j - j + 1 := by nlinarith [sq_nonneg (j - 1)]
  have hpos : 0 < t - j := sub_pos.mpr (lt_of_le_of_lt hbase hn')
  have hneg : j * j - j + 1 - t < 0 := sub_neg.mpr hn'
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg hpos hneg)

end FleetHelpers.OccupancyUniformIncidence
