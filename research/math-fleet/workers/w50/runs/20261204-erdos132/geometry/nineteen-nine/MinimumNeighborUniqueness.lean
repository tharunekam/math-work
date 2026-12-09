import PlanarGram

namespace Erdos132.MinimumNeighborUniqueness

/-- The short displacement bound gives a strict projection threshold toward a
diameter mate. -/
theorem projection_threshold {D L t : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (gap_lower : D-L ≤ t) (short_gap : 3*t^2 < 4*(D-L)^2) :
    0 < D^2+t^2-L^2 ∧ 3*D^2*t^2 < (D^2+t^2-L^2)^2 := by
  have diameter_positive : 0 < D := lt_trans radius_positive radius_order
  have gap_positive : 0 < D-L := sub_pos.mpr radius_order
  have displacement_positive : 0 < t := lt_of_lt_of_le gap_positive gap_lower
  have displacement_square := mul_nonneg (sub_nonneg.mpr gap_lower)
    (show 0 ≤ t+(D-L) by linarith)
  have lower : 2*D*(D-L) ≤ D^2+t^2-L^2 := by
    nlinarith only [displacement_square]
  have product_positive : 0 < 2*D*(D-L) := by positivity
  have threshold_positive : 0 < D^2+t^2-L^2 :=
    lt_of_lt_of_le product_positive lower
  have squared_lower := mul_nonneg (sub_nonneg.mpr lower)
    (show 0 ≤ (D^2+t^2-L^2)+2*D*(D-L) by linarith)
  have scaled_gap := mul_pos (mul_pos diameter_positive diameter_positive)
    (show 0 < 4*(D-L)^2-3*t^2 by linarith)
  exact ⟨threshold_positive, by nlinarith only [squared_lower, scaled_gap]⟩

/-- Two points on the short displacement circle, each within the smaller
radius of the same diameter mate, are closer than that displacement. -/
theorem nearby_points_close {D L t a b x y u v : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (gap_lower : D-L ≤ t) (short_gap : 3*t^2 < 4*(D-L)^2)
    (diameter_circle : a^2+b^2 = D^2)
    (first_circle : x^2+y^2 = t^2) (second_circle : u^2+v^2 = t^2)
    (first_short : (x-a)^2+(y-b)^2 ≤ L^2)
    (second_short : (u-a)^2+(v-b)^2 ≤ L^2) :
    (x-u)^2+(y-v)^2 < t^2 := by
  have threshold := projection_threshold radius_positive radius_order gap_lower short_gap
  have projection_lower : D^2+t^2-L^2 ≤ a*(x+u)+b*(y+v) := by
    nlinarith only [diameter_circle, first_circle, second_circle, first_short, second_short]
  have projection_positive : 0 < a*(x+u)+b*(y+v) :=
    lt_of_lt_of_le threshold.1 projection_lower
  have squared_lower := mul_nonneg (sub_nonneg.mpr projection_lower)
    (show 0 ≤ (a*(x+u)+b*(y+v))+(D^2+t^2-L^2) by linarith [threshold.1])
  have identity :
      (a*(x+u)+b*(y+v))^2+(a*(y+v)-b*(x+u))^2 =
        (a^2+b^2)*((x+u)^2+(y+v)^2) := by ring
  rw [diameter_circle] at identity
  have cauchy : (a*(x+u)+b*(y+v))^2 ≤ D^2*((x+u)^2+(y+v)^2) := by
    nlinarith only [identity, sq_nonneg (a*(y+v)-b*(x+u))]
  by_contra! contrary
  have sum_bound : (x+u)^2+(y+v)^2 ≤ 3*t^2 := by
    nlinarith only [first_circle, second_circle, contrary]
  have scaled_sum := mul_le_mul_of_nonneg_left sum_bound (sq_nonneg D)
  nlinarith only [threshold.2, squared_lower, cauchy, scaled_sum]

/-- A center has at most one neighbor at the global minimum distance when its
diameter mate supplies the common short-radius bound. -/
theorem minimum_neighbor_unique {o w u v : PlanarGram.Plane} {D L t : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (gap_lower : D-L ≤ t) (short_gap : 3*t^2 < 4*(D-L)^2)
    (diameter_circle : PlanarGram.sqDist o w = D^2)
    (first_circle : PlanarGram.sqDist o u = t^2)
    (second_circle : PlanarGram.sqDist o v = t^2)
    (first_short : PlanarGram.sqDist w u ≤ L^2)
    (second_short : PlanarGram.sqDist w v ≤ L^2)
    (minimum_distance : u ≠ v → t^2 ≤ PlanarGram.sqDist u v) : u = v := by
  by_contra distinct
  have lower := minimum_distance distinct
  rw [PlanarGram.sqDist_coords] at diameter_circle first_circle second_circle
    first_short second_short lower
  have close := nearby_points_close
    (a := w 0-o 0) (b := w 1-o 1)
    (x := u 0-o 0) (y := u 1-o 1) (u := v 0-o 0) (v := v 1-o 1)
    radius_positive radius_order gap_lower short_gap
    (by nlinarith only [diameter_circle])
    (by nlinarith only [first_circle])
    (by nlinarith only [second_circle])
    (by nlinarith only [first_short])
    (by nlinarith only [second_short])
  nlinarith only [close, lower]

end Erdos132.MinimumNeighborUniqueness

#print axioms Erdos132.MinimumNeighborUniqueness.projection_threshold
#print axioms Erdos132.MinimumNeighborUniqueness.nearby_points_close
#print axioms Erdos132.MinimumNeighborUniqueness.minimum_neighbor_unique
