import Mathlib

namespace Fleet661ReflectionProjection

-- Elementary real identities; research interfaces, not the root.
theorem projection_reflection_sq (x y u v : ℝ) (hG : u^2 + v^2 ≠ 0) :
    (2*(u*x+v*y)*u/(u^2+v^2))^2 +
      (2*(u*x+v*y)*v/(u^2+v^2))^2 =
      4*(u*x+v*y)^2/(u^2+v^2) := by
  field_simp
  <;> ring

theorem projection_norm_identity (x y u v : ℤ) :
    (u*x+v*y)^2 + (-v*x+u*y)^2 = (u^2+v^2)*(x^2+y^2) := by
  ring

theorem equal_sum_norm_product (x y a b : ℝ)
    (hs : x+y = a+b) (hn : x^2+y^2 = a^2+b^2) :
    x*y = a*b := by
  nlinarith [congrArg (fun t : ℝ => t^2) hs]

theorem equal_sum_product_pair (x y a b : ℝ)
    (hs : x+y = a+b) (hp : x*y = a*b) :
    x = a ∨ x = b := by
  have he : (x-a)*(x-b) = 0 := by
    calc
      (x-a)*(x-b) = x^2-x*(a+b)+a*b := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp he with h | h
  · left; linarith
  · right; linarith

end Fleet661ReflectionProjection
