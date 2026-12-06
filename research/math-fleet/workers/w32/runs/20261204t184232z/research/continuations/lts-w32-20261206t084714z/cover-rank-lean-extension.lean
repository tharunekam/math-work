import Mathlib

namespace Fleet661

/-- Two-slot affine expansion over a common characteristic-zero label field. -/
theorem cover_two_slot_expansion (x y a b : ℚ) :
    (x-a)*(y-b) = x*y-b*x-a*y+a*b := by ring

/-- Equality in a slot is equivalent to the zero two-slot product. -/
theorem cover_two_slot_zero_iff (x y a b : ℚ) :
    (x-a)*(y-b) = 0 ↔ x=a ∨ y=b := by
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]

end Fleet661
