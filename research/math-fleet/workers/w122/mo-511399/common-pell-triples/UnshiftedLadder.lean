import Mathlib.Tactic

namespace W122.UnshiftedLadder

theorem source_height (a b t s : ℤ) (ht : t ^ 2 - a * b * s ^ 2 = 1) :
    (t + a * s) ^ 2 - 1 = a * s * (2 * t + (a + b) * s) := by
  linear_combination ht

theorem coefficient_factor (a b n t s : ℤ)
    (hn : n ^ 2 - a * b = 1) (ht : t ^ 2 - a * b * s ^ 2 = 1) :
    a + b + 2 * (n + 1) *
      (n * (s * (2 * t + (a + b) * s)) + (t + a * s) * (t + b * s)) =
    (t + (n + 1) * s) *
      ((a + b) * (t + (n + 1) * s) + 2 * ((n + 1) * t + a * b * s)) := by
  linear_combination -(a + b) * ht + (2 * t * s + (a + b) * s ^ 2) * hn

theorem difference_gap (a b t s l w : ℤ) :
    1 + s * (2 * t + (a + b) * s) * (l * ((a + b) * l + 2 * w)) =
    ((a + b) * s * l + t * l + s * w) ^ 2 + 1 - (t * l - s * w) ^ 2 := by
  ring

theorem sum_gap (a b t s l w : ℤ) :
    let m := (a + b) * (t * l + s * w) + 2 * (t * w + a * b * s * l)
    (b - a) ^ 2 * (1 + s * (2 * t + (a + b) * s) * (l * ((a + b) * l + 2 * w))) =
      (m + (b - a) ^ 2 * s * l) ^ 2 + (b - a) ^ 2 - m ^ 2 := by
  dsimp
  ring

theorem no_square_between (h d y : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y)
    (hd : 1 < d ^ 2) (hgap : d ^ 2 < 2 * h) :
    y ^ 2 ≠ h ^ 2 + 1 - d ^ 2 := by
  intro heq
  by_cases hlt : y < h
  · have h₁ : 0 ≤ h - 1 - y := by omega
    have h₂ : 0 ≤ h - 1 + y := by omega
    nlinarith [mul_nonneg h₁ h₂]
  · have h₁ : 0 ≤ y - h := by omega
    have h₂ : 0 ≤ y + h := by omega
    nlinarith [mul_nonneg h₁ h₂]

end W122.UnshiftedLadder
