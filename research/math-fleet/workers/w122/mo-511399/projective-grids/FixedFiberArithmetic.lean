import Mathlib.Tactic.Ring

namespace SixInputs.FixedFiberArithmetic

theorem scaled_norm_difference (a b c x : ℤ) :
    c ^ 2 * ((2 * a * b * x + a + b) ^ 2 - (b - a) ^ 2) -
      b ^ 2 * ((2 * a * c * x + a + c) ^ 2 - (c - a) ^ 2) =
    4 * a * b * c * (c - b) * (1 + a * x) := by
  ring

theorem second_mark_factor (s A : ℚ) :
    (s - 1) * (1 - s ^ 2) + (s + 1) * s ^ 2 * (1 + s * A) ^ 2 =
      (1 + s ^ 2 * A) *
        ((s - 1) * (1 - s ^ 2) + (s + 1) * s ^ 2 * (1 + A)) := by
  ring

def dujellaInput (a : ℤ) : ℤ := 288 * a ^ 2 + 192 * a + 26

theorem dujella_two (a : ℤ) :
    (1 + 2 * a) * (1 + 2 * (3 * a + 1)) * (1 + 2 * (24 * a ^ 2 + 12 * a + 1)) =
      (3 * (2 * a + 1) * (4 * a + 1)) ^ 2 := by
  ring

theorem dujella_eight (a : ℤ) :
    (1 + 8 * a) * (1 + 8 * (3 * a + 1)) * (1 + 8 * (24 * a ^ 2 + 12 * a + 1)) =
      (3 * (8 * a + 1) * (8 * a + 3)) ^ 2 := by
  ring

theorem dujella_three (a : ℤ) :
    (1 + 3 * a) * (1 + 3 * (3 * a + 1)) * (1 + 3 * (24 * a ^ 2 + 12 * a + 1)) =
      4 * (3 * a + 1) ^ 2 * (6 * a + 1) * (9 * a + 4) := by
  ring

theorem dujella_moving (a : ℤ) :
    (1 + a * dujellaInput a) * (1 + (3 * a + 1) * dujellaInput a) *
      (1 + (24 * a ^ 2 + 12 * a + 1) * dujellaInput a) =
    (3 * (2 * a + 1) * (12 * a + 1) * (12 * a + 3) * (48 * a ^ 2 + 28 * a + 3)) ^ 2 := by
  unfold dujellaInput
  ring

end SixInputs.FixedFiberArithmetic
