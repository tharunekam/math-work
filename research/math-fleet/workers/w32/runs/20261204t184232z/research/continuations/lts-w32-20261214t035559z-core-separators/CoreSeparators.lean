import Mathlib

namespace W32CoreSeparators

def en (a b : ℤ) : ℤ := a*a-a*b+b*b

theorem norm_mul (a b c d : ℤ) :
    en (a*c-b*d) (a*d+b*c-b*d) = en a b * en c d := by
  unfold en
  ring

theorem norm_conj (a b : ℤ) : en (a-b) (-b) = en a b := by
  unfold en
  ring

theorem equal_norm_rotation (a b c d x y : ℤ) (h : en a b = en c d) :
    en (a*x-b*y) (a*y+b*x-b*y) = en (c*x-d*y) (c*y+d*x-d*y) := by
  rw [norm_mul, norm_mul, h]

theorem shell_width (s r : ℝ) (hs : r ≤ s) (hr : 0 < r) :
    (s+r/4)^2-(s-r/4)^2 ≥ r^2 := by
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hs)]

theorem scaled_label_injective (D x y : ℤ) (hD : D ≠ 0)
    (h : D^2*x = D^2*y) : x = y := by
  exact mul_left_cancel₀ (pow_ne_zero 2 hD) h

def seedA : Finset (ℤ × ℤ) := {(-7, -4), (-7, -3), (-6, -5), (-6, -4), (-6, -3), (-6, -2), (-6, -1), (-5, -6), (-5, -5), (-5, -4), (-5, -3), (-5, -2), (-5, -1), (-5, 0), (-5, 1), (-4, -7), (-4, -6), (-4, -5), (-4, -4), (-4, -3), (-4, -2), (-4, -1), (-4, 1), (-4, 2), (-4, 3), (-3, -7), (-3, -6), (-3, 3), (-3, 4), (-2, -6), (-2, 4), (-1, -6), (-1, -5), (-1, 4), (-1, 5), (0, -5), (0, 5), (1, -5), (1, -4), (1, 5), (1, 6), (2, -4), (2, 6), (3, -4), (3, -3), (3, 6), (3, 7), (4, -3), (4, -2), (4, -1), (4, 5), (4, 6), (4, 7), (5, -1), (5, 0), (5, 1), (5, 4), (5, 5), (5, 6), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (7, 3), (7, 4)}
def seedB : Finset (ℤ × ℤ) := {(-4, 0), (-3, -5), (-3, -4), (-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-2, -5), (-2, -4), (-2, -3), (-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (-2, 3), (-1, -4), (-1, -3), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, -4), (0, -3), (0, -2), (0, -1), (0, 1), (0, 2), (0, 3), (0, 4), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, -3), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3)}
def seedPalette : Finset ℤ :=
    (seedA ×ˢ seedB).image fun p =>
      en (p.1.1-p.2.1) (p.1.2-p.2.2)

theorem seedA_card : seedA.card = 66 := by decide
theorem seedB_card : seedB.card = 66 := by decide
theorem seed_disjoint : Disjoint seedA seedB := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem seed_palette_card : seedPalette.card = 37 := by decide

end W32CoreSeparators
