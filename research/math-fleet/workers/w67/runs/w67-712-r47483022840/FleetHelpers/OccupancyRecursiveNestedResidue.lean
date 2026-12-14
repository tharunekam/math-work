import Mathlib

namespace FleetHelpers.OccupancyRecursiveNestedResidue

/-- For a nine-label quadruple cover the pair excess is odd and positive. -/
theorem cover_pair (m d : ℕ) (h : 2 * m = 7 + d) : 1 ≤ d := by
  omega

/-- Sum the lower pair bounds at a point, then round to its residue class. -/
theorem cover_point (m d : ℕ) (h : 3 * m = 28 + d)
    (hpair : 8 ≤ 2 * d) : 5 ≤ d := by
  omega

/-- Sum the point bounds and round the total to a multiple of four. -/
theorem cover_nine (m d : ℕ) (h : 4 * m = 84 + d)
    (hpoint : 45 ≤ 3 * d) : 16 ≤ d ∧ 25 ≤ m := by
  omega

/-- In a packing the pair parity obstruction gives the maximum cardinality. -/
theorem packing_nine (m u : ℕ) (h : 4 * m + u = 84)
    (hpair : 36 ≤ 3 * u) : 12 ≤ u ∧ m ≤ 18 := by
  omega

/-- At the minimum mixed defect, a nonzero repeated degree has six neighbors.
The combinatorial neighbor bound is an input; the scalar conclusion is exact. -/
theorem mixed_minimum (m u d : ℕ) (ht : u + d = 12)
    (hinc : 4 * m + u = 84 + d) (hd : d ≤ 9)
    (hpositive : d = 0 ∨ 7 ≤ d) :
    (u = 12 ∧ d = 0) ∨ (u = 4 ∧ d = 8) := by
  omega

end FleetHelpers.OccupancyRecursiveNestedResidue
