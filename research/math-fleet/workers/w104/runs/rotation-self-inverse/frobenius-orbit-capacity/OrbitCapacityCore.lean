import Mathlib

namespace MathFleet.W104.FrobeniusOrbitCapacity

/-- The maximal greedy transfer into shorter orbits is an upper bound
on every feasible transfer. The remaining occupancy and the capacity
available for the next level are therefore bounded by the greedy values. -/
theorem greedy_step (s t p m stay out : ℕ)
    (hm : m ≤ p) (hs : stay + m = s)
    (hcap : stay + 2 * out ≤ 2 * t) :
    s - min s p ≤ 2 * t ∧
      out ≤ t - (s - min s p + 1) / 2 := by
  by_cases h : s ≤ p
  · rw [min_eq_left h]
    omega
  · have hp : p ≤ s := by omega
    rw [min_eq_right hp]
    omega

/-- Descending feasibility: every assignment must reserve at least this
many downward transfers at the current orbit length. -/
theorem reverse_step (s t m stay out : ℕ)
    (hs : stay + m = s) (hcap : stay + 2 * out ≤ 2 * t) :
    s + 2 * out - 2 * t ≤ m := by
  omega

/-- The degree-60 length-15/30 numerical capacity contradiction.
The finite-field shell counts and their realization remain separate. -/
theorem example_60 (stay15 down30 stay30 : ℕ)
    (h15 : stay15 = 16)
    (h15cap : stay15 + 2 * down30 ≤ 24)
    (h30 : stay30 + down30 = 1369)
    (h30cap : stay30 ≤ 1348) : False := by
  omega

end MathFleet.W104.FrobeniusOrbitCapacity
