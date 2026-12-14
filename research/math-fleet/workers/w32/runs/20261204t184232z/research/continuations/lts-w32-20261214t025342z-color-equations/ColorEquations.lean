import Mathlib

namespace W32ColorEquations

theorem eisensteinNormSwap (a b : ℤ) :
    a*a-a*b+b*b = (a-b)*(a-b)-(a-b)*(-b)+(-b)*(-b) := by ring

theorem pathColorChange {α : Type*} (c : α → Bool) (x y z : α)
    (h : c x ≠ c z) : c x ≠ c y ∨ c y ≠ c z := by
  by_cases hxy : c x = c y
  · right
    intro hyz
    exact h (hxy.trans hyz)
  · exact Or.inl hxy

theorem coreContainsBoth (a b n : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (h : n < a+b) : 0 < a ∧ 0 < b := by omega

theorem coreRadiusBudget (r t s x e : ℝ) (h : t+2*s < r)
    (hx : x ≤ t) (he : e ≤ 2*s) : x+e < r := by linarith

theorem componentTooLarge (a b n : ℕ) (h : a+b = 2*n)
    (hc : n < a) : b < n := by omega

end W32ColorEquations
