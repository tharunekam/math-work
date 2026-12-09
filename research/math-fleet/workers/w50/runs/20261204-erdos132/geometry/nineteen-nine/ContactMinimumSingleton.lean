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
  have horizontal_bound : x ≤ -b*radius := by
    by_contra! contrary
    have product := mul_pos (show 0 < b*radius+x by linarith)
      (show 0 < b*radius-x by linarith)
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

end Erdos132.ContactMinimumSingleton

#print axioms Erdos132.ContactMinimumSingleton.cone_component_bounds
#print axioms Erdos132.ContactMinimumSingleton.cone_dot_lower
