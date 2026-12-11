import Mathlib

namespace Fleet661.IncidenceMasks

-- Candidate research interfaces only. Not compiled in this continuation.
-- Exact common-label identity for consecutive Boolean layers.
theorem incidence_norm (q a b x y u v : ℤ)
    (hx : q * u = x + 1) (hy : q * v = y) :
    (1 + q * (a - (a + u))) ^ 2 + (q * (b - (b + v))) ^ 2 =
      x ^ 2 + y ^ 2 := by
  calc
    _ = (1 - q * u) ^ 2 + (-(q * v)) ^ 2 := by ring
    _ = _ := by rw [hx, hy]; ring

-- The selected split component of the exceptional factor is -1,
-- that of the remaining factors is zero; the complementary sum is -1-c.
theorem private_component_product (c : ℤ) :
    (-c) * (-(-1 - c)) = -c * (1 + c) := by ring

theorem private_component_decode (c : ℤ)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    -c * (1 + c) = if c = 1 then -2 else 0 := by
  rcases hc with h | h | h <;> subst c <;> norm_num

-- Coordinate expansion used to count all actual labels in the independent replay.
theorem squared_norm_expanded (x y u v : ℤ) :
    (x-u)^2 + (y-v)^2 = x^2 + y^2 + u^2 + v^2 - 2*(x*u+y*v) := by ring

end Fleet661.IncidenceMasks
