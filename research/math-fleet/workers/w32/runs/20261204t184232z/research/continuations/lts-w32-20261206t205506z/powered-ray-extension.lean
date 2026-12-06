import Mathlib

namespace Fleet661

theorem powered_ray_equal_sq_factor (A B C x y : ℤ)
    (h : A*x^2+B*x+C = A*y^2+B*y+C) :
    (x-y)*(A*(x+y)+B) = 0 := by
  linear_combination h

theorem powered_ray_equal_sq_sum (A B C x y : ℤ)
    (hxy : x ≠ y)
    (h : A*x^2+B*x+C = A*y^2+B*y+C) :
    A*(x+y)+B = 0 := by
  rcases mul_eq_zero.mp (powered_ray_equal_sq_factor A B C x y h) with hz | hz
  · exact False.elim (hxy (sub_eq_zero.mp hz))
  · exact hz

theorem powered_ray_no_three (A B C x y z : ℤ)
    (hA : A ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z)
    (hy : A*x^2+B*x+C = A*y^2+B*y+C)
    (hz : A*x^2+B*x+C = A*z^2+B*z+C) : False := by
  have h1 := powered_ray_equal_sq_sum A B C x y hxy hy
  have h2 := powered_ray_equal_sq_sum A B C x z hxz hz
  have h3 : A*(y-z) = 0 := by linear_combination h1-h2
  rcases mul_eq_zero.mp h3 with ha | hb
  · exact hA ha
  · exact hyz (sub_eq_zero.mp hb)

end Fleet661
