import Mathlib

namespace Erdos132.MinimumRankSeparation

private theorem quadratic_bound {L d : ℝ}
    (radius_positive : 0 < L) (radius_bound : L < 1)
    (lower : (1-L^2)^2 ≤ d*L^2*(4-L^2)) :
    4*(1-L)^2 < 3*d := by
  have gap_positive : 0 < 1-L := by linarith
  have gap_square := mul_pos gap_positive gap_positive
  have radius_square := mul_pos radius_positive radius_positive
  have radius_square_bound : L^2 < 1 := by
    have product := mul_pos gap_positive (show 0 < 1+L by linarith)
    nlinarith only [product]
  have coefficient_positive : 0 < L^2*(4-L^2) := by
    apply mul_pos
    · nlinarith only [radius_square]
    · linarith only [radius_square_bound]
  have first := mul_pos gap_square
    (show 0 < 3+12*L+8*L^2 by nlinarith [sq_nonneg L])
  have second := mul_pos
    (mul_pos (mul_pos radius_positive radius_positive) radius_positive)
    gap_positive
  have polynomial_positive : 0 < 3*(1+L)^2-4*L^2*(4-L^2) := by
    nlinarith only [first, second]
  have strict_product := mul_pos gap_square polynomial_positive
  by_contra! contrary
  have multiplied := mul_le_mul_of_nonneg_right contrary coefficient_positive.le
  nlinarith only [lower, multiplied, strict_product]

/-- Three unit diameter edges and two shorter cross edges separate the remaining
old pair from every common-mate displacement. -/
theorem normalized_three_diameters {L x y p q : ℝ}
    (radius_positive : 0 < L) (radius_bound : L < 1)
    (first_circle : (x-1)^2+y^2 = 1)
    (second_circle : p^2+q^2 = 1)
    (short_base : (p-1)^2+q^2 ≤ L^2)
    (short_cross : (x-p)^2+(y-q)^2 ≤ L^2) :
    4*(1-L)^2 < 3*(x^2+y^2) := by
  have radius_square_bound : L^2 < 1 := by
    have product := mul_pos (show 0 < 1-L by linarith)
      (show 0 < 1+L by linarith)
    nlinarith only [product]
  have chord_identity : x^2+y^2 = 2*x := by
    nlinarith only [first_circle]
  have x_nonnegative : 0 ≤ x := by
    nlinarith only [chord_identity, sq_nonneg x, sq_nonneg y]
  have p_upper : p ≤ 1 := by
    nlinarith only [second_circle, sq_nonneg q, sq_nonneg (p-1)]
  have p_lower : 2-L^2 ≤ 2*p := by
    nlinarith only [second_circle, short_base]
  have cap_product := mul_nonneg (show 0 ≤ 2*p-(2-L^2) by linarith)
    (show 0 ≤ 2*p+(2-L^2) by linarith)
  have height_bound : 4*q^2 ≤ L^2*(4-L^2) := by
    nlinarith only [second_circle, cap_product]
  have projection_product := mul_nonneg x_nonnegative
    (show 0 ≤ 1-p by linarith)
  have dot_bound : 1-L^2 ≤ 2*y*q := by
    nlinarith only [short_cross, second_circle, chord_identity, projection_product]
  have squared_dot := mul_nonneg (show 0 ≤ 2*y*q-(1-L^2) by linarith)
    (show 0 ≤ 2*y*q+(1-L^2) by linarith)
  have distance_nonnegative : 0 ≤ x^2+y^2 :=
    add_nonneg (sq_nonneg x) (sq_nonneg y)
  have cap_bound := mul_le_mul_of_nonneg_left height_bound distance_nonnegative
  have remaining_square := mul_nonneg (sq_nonneg x) (sq_nonneg q)
  have lower : (1-L^2)^2 ≤ (x^2+y^2)*L^2*(4-L^2) := by
    nlinarith only [squared_dot, cap_bound, remaining_square]
  exact quadratic_bound radius_positive radius_bound lower

/-- The separation of same-side circle centers is strictly below the old-pair
threshold when the inner height is at least sqrt(3)/2 times its radius. -/
theorem center_gap {D L h k : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (height_positive : 0 < h) (height_order : h < k)
    (height_floor : 3*L^2 ≤ 4*h^2)
    (circle_difference : k^2-h^2 = D^2-L^2) :
    3*(k-h)^2 < 4*(D-L)^2 := by
  have radius_gap : 0 < D-L := by linarith
  have center_gap : 0 < k-h := by linarith
  by_contra! contrary
  have first := mul_nonneg (show 0 ≤ 4*h^2-3*L^2 by linarith)
    (sq_nonneg (k-h))
  have second := mul_nonneg (sq_nonneg L)
    (show 0 ≤ 3*(k-h)^2-4*(D-L)^2 by linarith)
  have squared_products : (L*(D-L))^2 ≤ (h*(k-h))^2 := by
    nlinarith only [first, second]
  have ordered_products : L*(D-L) ≤ h*(k-h) := by
    by_contra! opposite
    have product := mul_pos (sub_pos.mpr opposite)
      (show 0 < L*(D-L)+h*(k-h) by positivity)
    nlinarith only [squared_products, product]
  have positive_square := mul_pos radius_gap radius_gap
  nlinarith only [circle_difference, contrary, ordered_products, positive_square]

/-- A fixed positive separation of the same two radius circles determines
the chord length. -/
theorem equal_chords {D L s₁ s₂ h₁ h₂ k₁ k₂ : ℝ}
    (first_nonnegative : 0 ≤ s₁) (second_nonnegative : 0 ≤ s₂)
    (positive_gap : 0 < k₁-h₁) (equal_gaps : k₁-h₁ = k₂-h₂)
    (first_inner : 4*h₁^2+s₁^2 = 4*L^2)
    (first_outer : 4*k₁^2+s₁^2 = 4*D^2)
    (second_inner : 4*h₂^2+s₂^2 = 4*L^2)
    (second_outer : 4*k₂^2+s₂^2 = 4*D^2) : s₁ = s₂ := by
  have first_factor : (k₁-h₁)*(k₁+h₁) = D^2-L^2 := by
    nlinarith only [first_inner, first_outer]
  have second_factor : (k₂-h₂)*(k₂+h₂) = D^2-L^2 := by
    nlinarith only [second_inner, second_outer]
  rw [← equal_gaps] at second_factor
  have product : (k₁-h₁)*((k₁+h₁)-(k₂+h₂)) = 0 := by
    nlinarith only [first_factor, second_factor]
  have equal_sums := (mul_eq_zero.mp product).resolve_left (ne_of_gt positive_gap)
  have equal_heights : h₁ = h₂ := by linarith only [equal_sums, equal_gaps]
  rw [equal_heights] at first_inner
  have chord_product : (s₁-s₂)*(s₁+s₂) = 0 := by
    nlinarith only [first_inner, second_inner]
  rcases mul_eq_zero.mp chord_product with equal | vanishing
  · linarith only [equal]
  · linarith only [vanishing, first_nonnegative, second_nonnegative]

/-- The scalar Ptolemy estimate is stronger than the common-mate threshold. -/
theorem ptolemy_gap {D L s : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (ptolemy_bound : D^2 ≤ s*L+L^2) : 2*(D-L) < s := by
  have gap_positive : 0 < D-L := by linarith
  have positive_square := mul_pos gap_positive gap_positive
  by_contra! contrary
  have product := mul_nonneg (show 0 ≤ 2*(D-L)-s by linarith)
    radius_positive.le
  nlinarith only [ptolemy_bound, positive_square, product]

/-- An opposite diameter matching gives the required bound at the two
remaining boundary pairs. -/
theorem ptolemy_separation {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P]
    [NormedAddTorsor E P] (a b v w : P) {D L : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (first_diameter : dist a v = D) (second_diameter : dist b w = D)
    (short_far : dist v w ≤ L) (short_first : dist b v ≤ L)
    (short_second : dist a w ≤ L) : 2*(D-L) < dist a b := by
  have ptolemy := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
    (V := E) a b v w
  rw [first_diameter, second_diameter] at ptolemy
  have first := mul_le_mul_of_nonneg_left short_far (dist_nonneg (x := a) (y := b))
  have second := mul_le_mul short_first short_second
    (dist_nonneg (x := a) (y := w)) radius_positive.le
  apply ptolemy_gap radius_positive radius_order
  nlinarith only [ptolemy, first, second]


/-- Ptolemy with a diameter-length far edge separates arbitrary endpoint pairs
when the two largest lengths differ by at most half the diameter. -/
theorem general_ptolemy_gap {D L s : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (radius_ratio : D ≤ 2*L)
    (ptolemy_bound : D^2 ≤ s*D+L^2) :
    4*(D-L)^2 < 3*s^2 := by
  have diameter_positive : 0 < D := by linarith
  have gap_positive : 0 < D-L := by linarith
  have ratio_product := mul_nonneg gap_positive.le
    (show 0 ≤ 2*L-D by linarith)
  have linear_bound : 3*(D-L) ≤ 2*s := by
    by_contra! contrary
    have product := mul_pos diameter_positive
      (show 0 < 3*(D-L)-2*s by linarith)
    nlinarith only [ptolemy_bound, ratio_product, product]
  have squared_bound := mul_nonneg
    (show 0 ≤ 2*s-3*(D-L) by linarith)
    (show 0 ≤ 2*s+3*(D-L) by linarith)
  have positive_square := mul_pos gap_positive gap_positive
  nlinarith only [squared_bound, positive_square]

/-- Two endpoints with no common diameter neighbor have short crossed pairs. -/
theorem general_ptolemy_separation {E P : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace P]
    [NormedAddTorsor E P] (a b v w : P) {D L : ℝ}
    (radius_positive : 0 < L) (radius_order : L < D)
    (radius_ratio : D ≤ 2*L)
    (first_diameter : dist a v = D) (second_diameter : dist b w = D)
    (far_bound : dist v w ≤ D) (short_first : dist b v ≤ L)
    (short_second : dist a w ≤ L) :
    4*(D-L)^2 < 3*(dist a b)^2 := by
  have ptolemy := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
    (V := E) a b v w
  rw [first_diameter, second_diameter] at ptolemy
  have first := mul_le_mul_of_nonneg_left far_bound
    (dist_nonneg (x := a) (y := b))
  have second := mul_le_mul short_first short_second
    (dist_nonneg (x := a) (y := w)) radius_positive.le
  apply general_ptolemy_gap radius_positive radius_order radius_ratio
  nlinarith only [ptolemy, first, second]

end Erdos132.MinimumRankSeparation

#print axioms Erdos132.MinimumRankSeparation.normalized_three_diameters
#print axioms Erdos132.MinimumRankSeparation.center_gap
#print axioms Erdos132.MinimumRankSeparation.equal_chords

#print axioms Erdos132.MinimumRankSeparation.ptolemy_gap
#print axioms Erdos132.MinimumRankSeparation.ptolemy_separation

#print axioms Erdos132.MinimumRankSeparation.general_ptolemy_gap
#print axioms Erdos132.MinimumRankSeparation.general_ptolemy_separation
