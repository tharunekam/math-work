import Mathlib

namespace Erdos132.FivePointGap

/-- A common diameter mate of two unit contacts lies farther from their chord
than the unit-circle center, when its distance to that center is at most one. -/
theorem ordered_centers {r s h k : ℝ}
    (radius : 1 < r) (chord_nonnegative : 0 ≤ s) (chord_bound : s ≤ 1)
    (height_nonnegative : 0 ≤ h)
    (unit_circle : h^2 + s^2/4 = 1)
    (diameter_circle : k^2 + s^2/4 = r^2)
    (center_distance : (k-h)^2 ≤ 1) : 0 < h ∧ h < k := by
  have chord_squared : s^2 ≤ 1 := by
    nlinarith [mul_nonneg chord_nonnegative (show 0 ≤ 1-s by linarith)]
  have height_positive : 0 < h := by nlinarith
  have radius_squared : 1 < r^2 := by
    have product := mul_pos (show 0 < r-1 by linarith)
      (show 0 < r+1 by linarith)
    nlinarith
  have greater_square : h^2 < k^2 := by nlinarith
  have k_positive : 0 < k := by
    by_contra! contrary
    have product := mul_nonpos_of_nonpos_of_nonneg contrary height_nonnegative
    nlinarith only [center_distance, greater_square, unit_circle, chord_squared, product]
  have greater_height : h < k := by
    by_contra! contrary
    have product := mul_nonneg (sub_nonneg.mpr contrary)
      (show 0 ≤ h+k by linarith)
    nlinarith only [greater_square, product]
  exact ⟨height_positive, greater_height⟩

/-- A third unit contact near the diameter center forces one of its distances
to the first two contacts to exceed the allowed diameter. -/
theorem third_contact_short_impossible {r s h k x y : ℝ}
    (height_positive : 0 < h) (height_order : h < k)
    (diameter_bound : r^2 ≤ 2)
    (unit_circle : h^2 + s^2/4 = 1)
    (third_unit : x^2 + (y-h)^2 = 1)
    (third_short : x^2 + (y-k)^2 ≤ 1)
    (left_bound : (x+s/2)^2 + y^2 ≤ r^2)
    (right_bound : (x-s/2)^2 + y^2 ≤ r^2) : False := by
  have height_sum : h+k ≤ 2*y := by
    by_contra! contrary
    have product := mul_pos (sub_pos.mpr height_order)
      (show 0 < h+k-2*y by linarith)
    nlinarith only [third_unit, third_short, product]
  have weighted := mul_le_mul_of_nonneg_left height_sum height_positive.le
  have strict_product := mul_pos height_positive (sub_pos.mpr height_order)
  nlinarith only [unit_circle, third_unit, diameter_bound,
    left_bound, right_bound, weighted, strict_product]

/-- A third unit contact is impossible when one pin distance is at most one
and the squared diameter is at most three. -/
theorem third_contact_with_short_side {r s h k x y : ℝ}
    (height_positive : 0 < h) (height_order : h < k)
    (diameter_bound : r^2 ≤ 3)
    (unit_circle : h^2 + s^2/4 = 1)
    (third_unit : x^2 + (y-h)^2 = 1)
    (third_short : x^2 + (y-k)^2 ≤ 1)
    (left_bound : (x+s/2)^2 + y^2 ≤ r^2)
    (right_bound : (x-s/2)^2 + y^2 ≤ 1) : False := by
  have height_sum : h+k ≤ 2*y := by
    by_contra! contrary
    have product := mul_pos (sub_pos.mpr height_order)
      (show 0 < h+k-2*y by linarith)
    nlinarith only [third_unit, third_short, product]
  have weighted := mul_le_mul_of_nonneg_left height_sum height_positive.le
  have strict_product := mul_pos height_positive (sub_pos.mpr height_order)
  nlinarith only [unit_circle, third_unit, diameter_bound,
    left_bound, right_bound, weighted, strict_product]

/-- The third simultaneous unit/diameter contact equals one of the two pins. -/
theorem third_contact_diameter {r s h k x y : ℝ}
    (height_order : h < k)
    (unit_circle : h^2 + s^2/4 = 1)
    (diameter_circle : k^2 + s^2/4 = r^2)
    (third_unit : x^2 + (y-h)^2 = 1)
    (third_diameter : x^2 + (y-k)^2 = r^2) :
    (x = -s/2 ∧ y = 0) ∨ (x = s/2 ∧ y = 0) := by
  have product : (k-h)*y = 0 := by nlinarith
  have zero_height : y = 0 :=
    (mul_eq_zero.mp product).resolve_left (ne_of_gt (sub_pos.mpr height_order))
  have pin_product : (x+s/2)*(x-s/2) = 0 := by
    rw [zero_height] at third_unit
    nlinarith only [unit_circle, third_unit]
  rcases mul_eq_zero.mp pin_product with left_pin | right_pin
  · exact Or.inl ⟨by linarith, zero_height⟩
  · exact Or.inr ⟨by linarith, zero_height⟩


/-- The normalized five-site penultimate-contact obstruction. -/
theorem no_third_contact {r s h k x y : ℝ}
    (radius : 1 < r) (diameter_bound : r^2 ≤ 2)
    (chord_nonnegative : 0 ≤ s) (chord_bound : s ≤ 1)
    (height_nonnegative : 0 ≤ h)
    (unit_circle : h^2 + s^2/4 = 1)
    (diameter_circle : k^2 + s^2/4 = r^2)
    (center_distance : (k-h)^2 ≤ 1)
    (third_unit : x^2 + (y-h)^2 = 1)
    (third_alternative : x^2 + (y-k)^2 ≤ 1 ∨ x^2 + (y-k)^2 = r^2)
    (left_bound : (x+s/2)^2 + y^2 ≤ r^2)
    (right_bound : (x-s/2)^2 + y^2 ≤ r^2)
    (distinct_left : ¬(x = -s/2 ∧ y = 0))
    (distinct_right : ¬(x = s/2 ∧ y = 0)) : False := by
  obtain ⟨height_positive, height_order⟩ := ordered_centers radius
    chord_nonnegative chord_bound height_nonnegative unit_circle
    diameter_circle center_distance
  rcases third_alternative with third_short | third_diameter
  · exact third_contact_short_impossible height_positive height_order
      diameter_bound unit_circle third_unit third_short left_bound right_bound
  · rcases third_contact_diameter height_order unit_circle diameter_circle
      third_unit third_diameter with left_pin | right_pin
    · exact distinct_left left_pin
    · exact distinct_right right_pin

/-- The five-site obstruction with one short side between the three contacts. -/
theorem no_third_contact_with_short_side {r s h k x y : ℝ}
    (radius : 1 < r) (diameter_bound : r^2 ≤ 3)
    (chord_nonnegative : 0 ≤ s) (chord_bound : s ≤ 1)
    (height_nonnegative : 0 ≤ h)
    (unit_circle : h^2 + s^2/4 = 1)
    (diameter_circle : k^2 + s^2/4 = r^2)
    (center_distance : (k-h)^2 ≤ 1)
    (third_unit : x^2 + (y-h)^2 = 1)
    (third_alternative : x^2 + (y-k)^2 ≤ 1 ∨ x^2 + (y-k)^2 = r^2)
    (left_bound : (x+s/2)^2 + y^2 ≤ r^2)
    (right_bound : (x-s/2)^2 + y^2 ≤ 1)
    (distinct_left : ¬(x = -s/2 ∧ y = 0))
    (distinct_right : ¬(x = s/2 ∧ y = 0)) : False := by
  obtain ⟨height_positive, height_order⟩ := ordered_centers radius
    chord_nonnegative chord_bound height_nonnegative unit_circle
    diameter_circle center_distance
  rcases third_alternative with third_short | third_diameter
  · exact third_contact_with_short_side height_positive height_order
      diameter_bound unit_circle third_unit third_short left_bound right_bound
  · rcases third_contact_diameter height_order unit_circle diameter_circle
      third_unit third_diameter with left_pin | right_pin
    · exact distinct_left left_pin
    · exact distinct_right right_pin

end Erdos132.FivePointGap

#print axioms Erdos132.FivePointGap.ordered_centers
#print axioms Erdos132.FivePointGap.third_contact_short_impossible
#print axioms Erdos132.FivePointGap.third_contact_diameter

#print axioms Erdos132.FivePointGap.no_third_contact

#print axioms Erdos132.FivePointGap.third_contact_with_short_side
#print axioms Erdos132.FivePointGap.no_third_contact_with_short_side
