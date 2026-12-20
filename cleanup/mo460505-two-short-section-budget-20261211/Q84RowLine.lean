import Mathlib

namespace MO460505.Q84RowLine

-- Scalar support for the geometric row-line proof.
theorem per_short_capacity (w k labelled : ℤ)
    (hl : 0 ≤ labelled) (h : 3*k + labelled ≤ 1+3*w) : k ≤ w := by
  omega

theorem single_deficit_plane (a : ℤ)
    (local_id : 3 = 1+a) (line_min : 3 ≤ a) : False := by
  omega

theorem nonmixed_six_capacity (special k : ℤ)
    (hs : special ≤ 2) (hc : 6-special ≤ k) (hw : k ≤ 3) : False := by
  omega

theorem double_deficit_capacity (d : ℤ)
    (hneed : 3 ≤ d) (havail : d ≤ 2) : False := by
  omega

end MO460505.Q84RowLine

#print axioms MO460505.Q84RowLine.per_short_capacity
#print axioms MO460505.Q84RowLine.single_deficit_plane
#print axioms MO460505.Q84RowLine.nonmixed_six_capacity
#print axioms MO460505.Q84RowLine.double_deficit_capacity
