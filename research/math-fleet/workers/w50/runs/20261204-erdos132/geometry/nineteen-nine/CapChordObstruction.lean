import CircleCapOrder

namespace Erdos132.CapChordObstruction

/-- Equal long spokes across a chord and a short spoke to its other endpoint
are incompatible with two points on opposite sides inside the contact disk. -/
theorem opposite_sides_impossible {c s bx by vx vy : ℝ}
    (s_positive : 0 < s) (short_arc : s ≤ c)
    (unit_circle : c^2 + s^2 = 1)
    (first_disk : bx^2 + by^2 ≤ 1) (second_disk : vx^2 + vy^2 ≤ 1)
    (opposite_sides : (bx-c)*(vx-c) < 0)
    (at_least_chord : 4*s^2 ≤ (vx-c)^2 + (vy-s)^2)
    (equal_spokes : (vx-c)^2 + (vy-s)^2 = (vx-bx)^2 + (vy-by)^2)
    (long_spoke : 1 < (vx-c)^2 + (vy-s)^2)
    (short_spoke : (vx-c)^2 + (vy+s)^2 ≤ 1) : False := by
  have c_positive : 0 < c := lt_of_lt_of_le s_positive short_arc
  have second_left : vx < c := by
    by_contra! in_cap
    have endpoint := CircleCapOrder.cap_farthest_endpoint c_positive s_positive
      unit_circle in_cap second_disk at_least_chord
    have zero : (bx-c)*(vx-c) = 0 := by
      rw [endpoint.1]
      ring
    linarith only [opposite_sides, zero]
  have first_right : c < bx := by
    by_contra! same_side
    have nonnegative := mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr same_side) (sub_nonpos.mpr second_left.le)
    linarith only [opposite_sides, nonnegative]
  refine CircleCapOrder.long_pair_short_third_impossible
    (c := c) (s := s) (p := bx-c) (q := s-by) (v := vx) (w := vy)
    s_positive short_arc unit_circle (sub_pos.mpr first_right)
    ?_ ?_ long_spoke short_spoke
  · convert first_disk using 1 <;> ring
  · convert equal_spokes using 1 <;> ring

end Erdos132.CapChordObstruction

#print axioms Erdos132.CapChordObstruction.opposite_sides_impossible
