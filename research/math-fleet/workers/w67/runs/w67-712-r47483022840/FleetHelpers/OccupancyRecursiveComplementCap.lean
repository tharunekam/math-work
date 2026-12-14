import Mathlib

namespace FleetHelpers.OccupancyRecursiveComplementCap

theorem degree_complement (v d : ℤ) :
    (v - 1 - d) * (v - 2 - d) =
      (v - 1) * (v - 2) - 2 * (v - 2) * d + d * (d - 1) := by
  ring

theorem triple_indicator (j : ℕ) (hj : j ≤ 3) :
    (if j = 0 then (1 : ℤ) else 0) =
      1 - (j : ℤ) + (j : ℤ) * ((j : ℤ) - 1) / 2 -
        (if j = 3 then 1 else 0) := by
  interval_cases j <;> norm_num

theorem combined_envelope (w t W0 W1 T1 : ℤ)
    (h0 : w ≤ W0) (h1 : w ≤ W1) (ht : 3 * t ≤ w) (ht1 : t ≤ T1) :
    w ≤ min W0 W1 ∧ t ≤ min (min W0 W1 / 3) T1 := by
  have hw : w ≤ min W0 W1 := le_min h0 h1
  refine ⟨hw, le_min ?_ ht1⟩
  omega

end FleetHelpers.OccupancyRecursiveComplementCap
