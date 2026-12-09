import CircleCapOrder

namespace Erdos132.CapChordObstruction

/-- Equal long spokes across a chord and a short spoke to its other endpoint
are incompatible with two points on opposite sides inside the contact disk. -/
theorem opposite_sides_impossible {c s b_x b_y v_x v_y : ℝ}
    (s_positive : 0 < s) (short_arc : s ≤ c)
    (unit_circle : c^2 + s^2 = 1)
    (first_disk : b_x^2 + b_y^2 ≤ 1) (second_disk : v_x^2 + v_y^2 ≤ 1)
    (opposite_sides : (b_x-c)*(v_x-c) < 0)
    (at_least_chord : 4*s^2 ≤ (v_x-c)^2 + (v_y-s)^2)
    (equal_spokes : (v_x-c)^2 + (v_y-s)^2 = (v_x-b_x)^2 + (v_y-b_y)^2)
    (long_spoke : 1 < (v_x-c)^2 + (v_y-s)^2)
    (short_spoke : (v_x-c)^2 + (v_y+s)^2 ≤ 1) : False := by
  have c_positive : 0 < c := lt_of_lt_of_le s_positive short_arc
  have second_left : v_x < c := by
    by_contra! in_cap
    have endpoint := CircleCapOrder.cap_farthest_endpoint c_positive s_positive
      unit_circle in_cap second_disk at_least_chord
    have zero : (b_x-c)*(v_x-c) = 0 := by
      rw [endpoint.1]
      ring
    linarith only [opposite_sides, zero]
  have first_right : c < b_x := by
    by_contra! same_side
    have nonnegative := mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr same_side) (sub_nonpos.mpr second_left.le)
    linarith only [opposite_sides, nonnegative]
  refine CircleCapOrder.long_pair_short_third_impossible
    (c := c) (s := s) (p := b_x-c) (q := s-b_y) (v := v_x) (w := v_y)
    s_positive short_arc unit_circle (sub_pos.mpr first_right)
    ?_ ?_ long_spoke short_spoke
  · convert first_disk using 1 <;> ring
  · convert equal_spokes using 1 <;> ring

end Erdos132.CapChordObstruction

#print axioms Erdos132.CapChordObstruction.opposite_sides_impossible
