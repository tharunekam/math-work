import Mathlib

namespace Erdos132.ContactMinimumSingleton

private theorem interval_of_square {value bound : ℝ}
    (bound_nonnegative : 0 ≤ bound) (square_bound : value^2 ≤ bound^2) :
    -bound ≤ value ∧ value ≤ bound := by
  constructor
  · by_contra! contrary
    have product := mul_pos (show 0 < -bound-value by linarith)
      (show 0 < bound-value by linarith)
    nlinarith only [square_bound, product]
  · by_contra! contrary
    have product := mul_pos (show 0 < value-bound by linarith)
      (show 0 < value+bound by linarith)
    nlinarith only [square_bound, product]

/-- A vector in the cone behind two short-arc contacts has explicit bounds
on its horizontal and vertical components. -/
theorem cone_component_bounds {h b radius x y : ℝ}
    (h_positive : 0 < h) (b_positive : 0 < b)
    (radius_nonnegative : 0 ≤ radius) (unit_circle : h^2+b^2 = 1)
    (length : x^2+y^2 = radius^2)
    (upper_cone : h*x+b*y ≤ 0) (lower_cone : h*x-b*y ≤ 0) :
    x ≤ -b*radius ∧ -(h*radius) ≤ y ∧ y ≤ h*radius := by
  have horizontal_nonpositive : x ≤ 0 := by
    by_contra! positive
    have product := mul_pos h_positive positive
    linarith only [upper_cone, lower_cone, product]
  have cone_product := mul_nonneg_of_nonpos_of_nonpos upper_cone lower_cone
  have horizontal_identity :
      x^2-(b*radius)^2 = (h*x+b*y)*(h*x-b*y) := by
    linear_combination -(x^2)*unit_circle + (b^2)*length
  have horizontal_square : (b*radius)^2 ≤ x^2 := by
    linarith only [horizontal_identity, cone_product]
  have radial_nonnegative : 0 ≤ b*radius := mul_nonneg b_positive.le radius_nonnegative
  have horizontal_bound : x ≤ -b*radius := by
    by_contra! contrary
    have product := mul_pos (show 0 < b*radius+x by linarith)
      (show 0 < b*radius-x by linarith only [contrary, horizontal_nonpositive, radial_nonnegative])
    nlinarith only [horizontal_square, product]
  have vertical_identity :
      (h*radius)^2-y^2 = x^2-(b*radius)^2 := by
    linear_combination (radius^2)*unit_circle - length
  have vertical_square : y^2 ≤ (h*radius)^2 := by
    linarith only [horizontal_square, vertical_identity]
  exact ⟨horizontal_bound,
    interval_of_square (mul_nonneg h_positive.le radius_nonnegative) vertical_square⟩

/-- Two vectors in the contact cone have a lower bound on their inner product. -/
theorem cone_dot_lower {h b firstRadius secondRadius x y r z : ℝ}
    (h_positive : 0 < h) (b_positive : 0 < b)
    (first_nonnegative : 0 ≤ firstRadius) (second_nonnegative : 0 ≤ secondRadius)
    (unit_circle : h^2+b^2 = 1)
    (first_length : x^2+y^2 = firstRadius^2)
    (second_length : r^2+z^2 = secondRadius^2)
    (first_upper : h*x+b*y ≤ 0) (first_lower : h*x-b*y ≤ 0)
    (second_upper : h*r+b*z ≤ 0) (second_lower : h*r-b*z ≤ 0) :
    (b^2-h^2)*firstRadius*secondRadius ≤ x*r+y*z := by
  obtain ⟨x_bound, y_lower, y_upper⟩ :=
    cone_component_bounds h_positive b_positive first_nonnegative unit_circle
      first_length first_upper first_lower
  obtain ⟨r_bound, z_lower, z_upper⟩ :=
    cone_component_bounds h_positive b_positive second_nonnegative unit_circle
      second_length second_upper second_lower
  have horizontal_product := mul_le_mul
    (show b*firstRadius ≤ -x by linarith)
    (show b*secondRadius ≤ -r by linarith)
    (mul_nonneg b_positive.le second_nonnegative)
    (show 0 ≤ -x by nlinarith only [x_bound, mul_nonneg b_positive.le first_nonnegative])
  have vertical_product : -(h^2*firstRadius*secondRadius) ≤ y*z := by
    by_cases y_nonnegative : 0 ≤ y
    · have first_product := mul_nonneg y_nonnegative (show 0 ≤ z+h*secondRadius by linarith)
      have second_product := mul_nonneg (show 0 ≤ h*firstRadius-y by linarith)
        (mul_nonneg h_positive.le second_nonnegative)
      nlinarith only [first_product, second_product]
    · have y_nonpositive : y ≤ 0 := le_of_not_ge y_nonnegative
      have first_product := mul_nonneg_of_nonpos_of_nonpos y_nonpositive
        (show z-h*secondRadius ≤ 0 by linarith)
      have second_product := mul_nonneg (show 0 ≤ y+h*firstRadius by linarith)
        (mul_nonneg h_positive.le second_nonnegative)
      nlinarith only [first_product, second_product]
  nlinarith only [horizontal_product, vertical_product]


/-- A second old minimum neighbor lying behind both contacts cannot have a
diameter mate within the observer's short-radius disk. -/
theorem diameter_mate_impossible {h b D t q x y r z : ℝ}
    (h_positive : 0 < h) (b_positive : 0 < b)
    (short_chord : 4*b^2 ≤ 1) (unit_circle : h^2+b^2 = 1)
    (diameter_long : 1 < D) (minimum_positive : 0 < t)
    (diameter_value : D^2 = 1+2*h*t+t^2)
    (short_gap : 2*D*t < 1)
    (neighbor_length : x^2+y^2 = t^2)
    (mate_length : r^2+z^2 = q^2)
    (mate_nonnegative : 0 ≤ q) (mate_inside : q ≤ 1)
    (triangle_bound : D ≤ t+q)
    (neighbor_upper : (x+h)^2+(y-b)^2 ≤ 1)
    (neighbor_lower : (x+h)^2+(y+b)^2 ≤ 1)
    (mate_upper : (r+h)^2+(z-b)^2 ≤ D^2)
    (mate_lower : (r+h)^2+(z+b)^2 ≤ D^2)
    (diameter : (x-r)^2+(y-z)^2 = D^2) : False := by
  have product_nonnegative := mul_nonneg
    (show 0 ≤ D-1 by linarith) minimum_positive.le
  have gap_positive : 0 < D-t := by
    nlinarith only [diameter_long, short_gap, product_nonnegative]
  have squared_triangle := mul_nonneg
    (show 0 ≤ q-(D-t) by linarith only [triangle_bound])
    (show 0 ≤ q+(D-t) by linarith only [mate_nonnegative, gap_positive])
  have mate_large : D^2-1 < q^2 := by
    nlinarith only [squared_triangle, short_gap, sq_nonneg t]
  have first_upper : h*x+b*y ≤ 0 := by
    nlinarith only [neighbor_lower, neighbor_length, unit_circle, sq_nonneg t]
  have first_lower : h*x-b*y ≤ 0 := by
    nlinarith only [neighbor_upper, neighbor_length, unit_circle, sq_nonneg t]
  have second_upper : h*r+b*z ≤ 0 := by
    nlinarith only [mate_lower, mate_length, unit_circle, mate_large]
  have second_lower : h*r-b*z ≤ 0 := by
    nlinarith only [mate_upper, mate_length, unit_circle, mate_large]
  have lower := cone_dot_lower h_positive b_positive minimum_positive.le mate_nonnegative
    unit_circle neighbor_length mate_length
    first_upper first_lower second_upper second_lower
  have coefficient_nonpositive : b^2-h^2 ≤ 0 := by
    linarith only [unit_circle, short_chord]
  have adjusted := mul_le_mul_of_nonpos_left mate_inside
    (mul_nonpos_of_nonpos_of_nonneg coefficient_nonpositive minimum_positive.le)
  have dot_lower : (b^2-h^2)*t ≤ x*r+y*z := by
    nlinarith only [lower, adjusted]
  have h_square : h^2 < 1 := by
    nlinarith only [unit_circle, mul_pos b_positive b_positive]
  have h_lt_one : h < 1 := by
    nlinarith only [h_square, sq_nonneg (h-1)]
  have coefficient_gap := mul_pos (sub_pos.mpr h_lt_one)
    (show 0 < 1+2*h by linarith only [h_positive])
  have coefficient_better : -h < b^2-h^2 := by
    nlinarith only [unit_circle, coefficient_gap]
  have dot_strict : -(h*t) < x*r+y*z := by
    have scaled := mul_lt_mul_of_pos_right coefficient_better minimum_positive
    nlinarith only [scaled, dot_lower]
  have mate_square : q^2 ≤ 1 := by
    have product := mul_nonneg (show 0 ≤ 1-q by linarith only [mate_inside])
      (show 0 ≤ 1+q by linarith only [mate_nonnegative])
    nlinarith only [product]
  nlinarith only [neighbor_length, mate_length, diameter, diameter_value, mate_square, dot_strict]

end Erdos132.ContactMinimumSingleton

#print axioms Erdos132.ContactMinimumSingleton.cone_component_bounds
#print axioms Erdos132.ContactMinimumSingleton.cone_dot_lower

#print axioms Erdos132.ContactMinimumSingleton.diameter_mate_impossible
