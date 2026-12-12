import Mathlib

namespace W32LocalTransport

theorem real_part_eq_square (a b c d x y : ℤ)
    (h : (a*x-b*y)^2 = (c*x-d*y)^2) :
    (a-c)*x-(b-d)*y = 0 ∨ (a+c)*x-(b+d)*y = 0 := by
  have hh : ((a*x-b*y)-(c*x-d*y))*((a*x-b*y)+(c*x-d*y)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hh with h₁ | h₂
  · left; linarith
  · right; linarith

theorem primitive_perpendicular_norm (x y k : ℤ) :
    (k*y)^2+(k*x)^2 = k^2*(x^2+y^2) := by ring

theorem seed_perpendicular_norm :
    (241 : ℤ)^2+442^2 = 5*173*293 := by norm_num

theorem seed_sum_re (x y : ℤ) :
    (-442*x-391*y)+(442*x+91*y) = -300*y := by ring

theorem seed_diff_re (x y : ℤ) :
    (-442*x-391*y)-(442*x+91*y) = -2*(442*x+241*y) := by ring

end W32LocalTransport
