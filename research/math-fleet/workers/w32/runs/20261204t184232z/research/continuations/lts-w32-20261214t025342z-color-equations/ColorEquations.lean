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

def seedA : Finset (ℤ × ℤ) := {(4, 2), (2, 4), (-2, 2), (-4, -1), (-3, -4), (1, -3), (4, 1), (3, 4), (-1, 3), (-3, -3), (0, -3), (3, 0), (3, 3), (0, 3), (-3, 0), (-3, -2), (-1, -3), (2, -1), (3, 2), (1, 3), (-2, 1), (-3, -1), (-2, -3), (1, -2), (3, 1), (2, 3), (-1, 2), (-2, -2), (0, -2), (2, 0), (2, 2), (0, 2), (-2, 0), (-2, -1), (-1, -2), (1, -1), (2, 1), (1, 2), (-1, 1), (-1, -1), (0, -1), (1, 0), (1, 1), (0, 1), (-1, 0)}

def seedB : Finset (ℤ × ℤ) := {(-5, -5), (0, -5), (5, 0), (5, 5), (0, 5), (-5, 0), (-5, -4), (-1, -5), (4, -1), (5, 4), (1, 5), (-4, 1), (-5, -3), (-2, -5), (3, -2), (5, 3), (2, 5), (-3, 2), (-5, -2), (-3, -5), (2, -3), (5, 2), (3, 5), (-2, 3), (-5, -1), (-4, -5), (1, -4), (5, 1), (4, 5), (-1, 4), (-4, -4), (0, -4), (4, 0), (4, 4), (0, 4), (-4, 0), (-4, -3), (-1, -4), (3, -1), (4, 3), (1, 4), (-3, 1), (-4, -2), (-2, -4), (2, -2)}

def seedPalette : Finset ℤ :=
    (seedA ×ˢ seedB).image fun p =>
      (p.1.1-p.2.1)^2-(p.1.1-p.2.1)*(p.1.2-p.2.2)+(p.1.2-p.2.2)^2

theorem seedA_card : seedA.card = 45 := by decide

theorem seedB_card : seedB.card = 45 := by decide

theorem seed_disjoint : Disjoint seedA seedB := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem seed_palette_card : seedPalette.card = 27 := by decide

end W32ColorEquations
