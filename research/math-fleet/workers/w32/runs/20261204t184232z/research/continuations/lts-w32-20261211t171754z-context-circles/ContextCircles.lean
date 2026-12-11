import Mathlib
namespace Fleet661
theorem context_circle_eliminate (a b c d A B C D x y : ℝ)
    (h : a * (x^2+y^2) + b*x + c*y + d = 0)
    (h' : A * (x^2+y^2) + B*x + C*y + D = 0) :
    (a*B-A*b)*x + (a*C-A*c)*y + (a*D-A*d) = 0 := by
  linear_combination a*h' - A*h

theorem context_mixed_target_square (p q r l : ℝ)
    (hl : l ≠ 0) (hdisc : r = l^2*q) (hconstant : r = l*(p-4)) :
    r*q = (p-4)^2 := by
  have h : l * (l*q-(p-4)) = 0 := by
    linear_combination hconstant - hdisc
  have h' : l*q = p-4 := by
    rcases mul_eq_zero.mp h with h0 | h0
    · exact (hl h0).elim
    · linarith
  calc
    r*q = (l*q)^2 := by rw [hdisc]; ring
    _ = (p-4)^2 := by rw [h']
end Fleet661
