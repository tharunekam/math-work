import Mathlib
import ThreeContactGeometry
import WeightedDiameterMates

namespace Erdos132.MinimumContactGeometry

open Erdos132.ThreeContactGeometry (Plane normSq dot det)

open scoped BigOperators

noncomputable section

/-- Three pairwise obtuse directions have positive barycentric weights
with weighted mean zero. The first two directions have equal positive norm. -/
theorem positive_weights_of_negative_dots {A B C : Plane} {s : ℝ}
    (radius_square_positive : 0 < s)
    (first_norm : normSq A = s) (second_norm : normSq B = s)
    (first_dot : dot A B < 0) (second_dot : dot A C < 0)
    (third_dot : dot B C < 0) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧
      a*A 0+b*B 0+c*C 0 = 0 ∧ a*A 1+b*B 1+c*C 1 = 0 := by
  have lagrange :
      (det A B)^2+(dot A B)^2 = s^2 := by
    calc
      _ = normSq A*normSq B := by
        unfold normSq dot det
        ring
      _ = s^2 := by rw [first_norm, second_norm]; ring
  have gram_nonnegative : 0 ≤ s^2-(dot A B)^2 := by
    nlinarith only [lagrange, sq_nonneg (det A B)]
  have gram_positive : 0 < s^2-(dot A B)^2 := by
    by_contra! contrary
    have zero : s^2-(dot A B)^2 = 0 :=
      le_antisymm contrary gram_nonnegative
    have product : (dot A B+s)*(dot A B-s) = 0 := by
      nlinarith only [zero]
    have difference_nonzero : dot A B-s ≠ 0 := by
      linarith only [first_dot, radius_square_positive]
    have opposite : dot A B = -s := by
      have sum_zero := (mul_eq_zero.mp product).resolve_right difference_nonzero
      linarith only [sum_zero]
    have sum_identity :
        (dot A C+dot B C)^2+(det A C+det B C)^2 = 0 := by
      calc
        _ = (normSq A+normSq B+2*dot A B)*normSq C := by
          unfold normSq dot det
          ring
        _ = 0 := by rw [first_norm, second_norm, opposite]; ring
    have dot_sum_negative : dot A C+dot B C < 0 :=
      add_neg second_dot third_dot
    have square_positive := mul_pos (neg_pos.mpr dot_sum_negative)
      (neg_pos.mpr dot_sum_negative)
    nlinarith only [sum_identity, square_positive, sq_nonneg (det A C+det B C)]
  let first := dot A B*dot B C-s*dot A C
  let second := dot A B*dot A C-s*dot B C
  let third := s^2-(dot A B)^2
  have first_positive : 0 < first := by
    have first_product := mul_pos (neg_pos.mpr first_dot) (neg_pos.mpr third_dot)
    have second_product := mul_pos radius_square_positive (neg_pos.mpr second_dot)
    dsimp [first]
    nlinarith only [first_product, second_product]
  have second_positive : 0 < second := by
    have first_product := mul_pos (neg_pos.mpr first_dot) (neg_pos.mpr second_dot)
    have second_product := mul_pos radius_square_positive (neg_pos.mpr third_dot)
    dsimp [second]
    nlinarith only [first_product, second_product]
  have third_positive : 0 < third := gram_positive
  have coordinate_zero (i : Fin 2) :
      first*A i+second*B i+third*C i = 0 := by
    have horizontal :
        (normSq A*normSq B-(dot A B)^2)*C 0+
          (dot A B*dot B C-normSq B*dot A C)*A 0+
          (dot A B*dot A C-normSq A*dot B C)*B 0 = 0 := by
      unfold normSq dot
      ring
    have vertical :
        (normSq A*normSq B-(dot A B)^2)*C 1+
          (dot A B*dot B C-normSq B*dot A C)*A 1+
          (dot A B*dot A C-normSq A*dot B C)*B 1 = 0 := by
      unfold normSq dot
      ring
    rw [first_norm, second_norm] at horizontal vertical
    fin_cases i <;>
      dsimp [first, second, third] <;>
      nlinarith only [horizontal, vertical]
  let mass := first+second+third
  have mass_positive : 0 < mass := by
    dsimp [mass]
    linarith only [first_positive, second_positive, third_positive]
  refine ⟨first/mass, second/mass, third/mass,
    div_pos first_positive mass_positive, div_pos second_positive mass_positive,
    div_pos third_positive mass_positive, ?_, ?_, ?_⟩
  · calc
      first/mass+second/mass+third/mass = (first+second+third)/mass := by ring
      _ = 1 := div_self (ne_of_gt mass_positive)
  · calc
      first/mass*A 0+second/mass*B 0+third/mass*C 0 =
          (first*A 0+second*B 0+third*C 0)/mass := by ring
      _ = 0 := by rw [coordinate_zero 0, zero_div]
  · calc
      first/mass*A 1+second/mass*B 1+third/mass*C 1 =
          (first*A 1+second*B 1+third*C 1)/mass := by ring
      _ = 0 := by rw [coordinate_zero 1, zero_div]

/-- A chord longer than sqrt two times the common radius has negative
central dot product. -/
theorem negative_dot_of_long_chord {A B : Plane} {s : ℝ}
    (first_norm : normSq A = s) (second_norm : normSq B = s)
    (chord : 2*s < PlanarGram.sqDist A B) : dot A B < 0 := by
  rw [PlanarGram.sqDist_coords] at chord
  unfold normSq at first_norm second_norm
  unfold dot
  nlinarith only [first_norm, second_norm, chord]

/-- Three equal-radius points with all squared chords greater than twice
the squared radius surround the origin with strictly positive weights. -/
theorem three_circle_weights {A B C : Plane} {s : ℝ}
    (radius_square_positive : 0 < s)
    (first_norm : normSq A = s) (second_norm : normSq B = s)
    (third_norm : normSq C = s)
    (first_chord : 2*s < PlanarGram.sqDist A B)
    (second_chord : 2*s < PlanarGram.sqDist A C)
    (third_chord : 2*s < PlanarGram.sqDist B C) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧
      a*A 0+b*B 0+c*C 0 = 0 ∧ a*A 1+b*B 1+c*C 1 = 0 :=
  positive_weights_of_negative_dots radius_square_positive first_norm second_norm
    (negative_dot_of_long_chord first_norm second_norm first_chord)
    (negative_dot_of_long_chord first_norm third_norm second_chord)
    (negative_dot_of_long_chord second_norm third_norm third_chord)

/-- The surrounding-weight statement at an arbitrary circle center. -/
theorem three_circle_weights_at {u A B C : Plane} {s : ℝ}
    (radius_square_positive : 0 < s)
    (first_radius : PlanarGram.sqDist u A = s)
    (second_radius : PlanarGram.sqDist u B = s)
    (third_radius : PlanarGram.sqDist u C = s)
    (first_chord : 2*s < PlanarGram.sqDist A B)
    (second_chord : 2*s < PlanarGram.sqDist A C)
    (third_chord : 2*s < PlanarGram.sqDist B C) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧
      a*A 0+b*B 0+c*C 0 = u 0 ∧ a*A 1+b*B 1+c*C 1 = u 1 := by
  have translated_norm (P : Plane) :
      normSq (P-u) = PlanarGram.sqDist u P := by
    simp only [normSq, PlanarGram.sqDist_coords, PiLp.sub_apply]
    ring
  have translated_distance (P Q : Plane) :
      PlanarGram.sqDist (P-u) (Q-u) = PlanarGram.sqDist P Q := by
    simp only [PlanarGram.sqDist_coords, PiLp.sub_apply]
    ring
  obtain ⟨a, b, c, first_positive, second_positive, third_positive,
      mass, horizontal, vertical⟩ := three_circle_weights
    (A := A-u) (B := B-u) (C := C-u) radius_square_positive
    (by rw [translated_norm, first_radius])
    (by rw [translated_norm, second_radius])
    (by rw [translated_norm, third_radius])
    (by rw [translated_distance]; exact first_chord)
    (by rw [translated_distance]; exact second_chord)
    (by rw [translated_distance]; exact third_chord)
  refine ⟨a, b, c, first_positive, second_positive, third_positive, mass, ?_, ?_⟩
  · simp only [PiLp.sub_apply] at horizontal
    linear_combination horizontal+u 0*mass
  · simp only [PiLp.sub_apply] at vertical
    linear_combination vertical+u 1*mass

/-- The circle separation and barycentric reduction combine with the
weighted diameter-mate obstruction in arbitrary planar coordinates. -/
theorem three_minimum_mates_impossible (points mates : Fin 3 → Plane)
    {h D t : ℝ}
    (height_positive : 0 < h) (minimum_positive : 0 < t)
    (radii : ∀ i, normSq (points i) = t^2)
    (chords : ∀ i j, i < j → 2*t^2 < PlanarGram.sqDist (points i) (points j))
    (mate_inside : ∀ i, normSq (mates i) ≤ 1)
    (paired_diameters : ∀ i, PlanarGram.sqDist (mates i) (points i) = D^2)
    (mate_separations : ∀ i j, i < j →
      PlanarGram.sqDist (mates i) (mates j) ≤ D^2)
    (diameter_value : D^2 = 1+t^2+2*h*t)
    (height_gap : D^2 < 3*h^2) : False := by
  obtain ⟨a, b, c, first_positive, second_positive, third_positive,
      mass, horizontal, vertical⟩ := three_circle_weights
    (A := points 0) (B := points 1) (C := points 2)
    (pow_pos minimum_positive 2) (radii 0) (radii 1) (radii 2)
    (chords 0 1 (by decide)) (chords 0 2 (by decide)) (chords 1 2 (by decide))
  let weight : Fin 3 → ℝ := ![a,b,c]
  have nonnegative : ∀ i, 0 ≤ weight i := by
    intro i
    fin_cases i
    · simpa [weight] using first_positive.le
    · simpa [weight] using second_positive.le
    · simpa [weight] using third_positive.le
  have weight_sum : ∑ i, weight i = 1 := by
    simpa [weight, Fin.sum_univ_three] using mass
  have centered_x : ∑ i, weight i*(points i) 0 = 0 := by
    simpa [weight, Fin.sum_univ_three] using horizontal
  have centered_y : ∑ i, weight i*(points i) 1 = 0 := by
    simpa [weight, Fin.sum_univ_three] using vertical
  apply Erdos132.WeightedDiameterMates.weighted_three_mates_impossible
    weight (fun i => (points i) 0) (fun i => (points i) 1)
    (fun i => (mates i) 0) (fun i => (mates i) 1)
    nonnegative weight_sum centered_x centered_y height_positive minimum_positive
  · intro i
    simpa only [normSq] using radii i
  · intro i
    simpa only [normSq] using mate_inside i
  · intro i
    simpa only [PlanarGram.sqDist_coords] using paired_diameters i
  · intro i j ordered
    simpa only [PlanarGram.sqDist_coords] using mate_separations i j ordered
  · exact diameter_value
  · exact height_gap

end

end Erdos132.MinimumContactGeometry

#print axioms Erdos132.MinimumContactGeometry.positive_weights_of_negative_dots
#print axioms Erdos132.MinimumContactGeometry.negative_dot_of_long_chord
#print axioms Erdos132.MinimumContactGeometry.three_circle_weights

#print axioms Erdos132.MinimumContactGeometry.three_circle_weights_at

#print axioms Erdos132.MinimumContactGeometry.three_minimum_mates_impossible
