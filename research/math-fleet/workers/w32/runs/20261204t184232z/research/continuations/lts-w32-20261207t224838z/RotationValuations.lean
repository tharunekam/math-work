import Mathlib

namespace Fleet661

-- Arithmetic of the capped additive valuation syndrome.
theorem rotation_truncated_sum (e x y a b : ℕ)
    (hx : min e x = min e a) (hy : min e y = min e b) :
    min e (x+y) = min e (a+b) := by
  omega

theorem rotation_split_graph_field {F : Type*} [Field F]
    (a b u v : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    (u*a)*(v*b)=0 ↔ a=0 ∨ b=0 := by
  simp [mul_eq_zero, hu, hv]

end Fleet661
