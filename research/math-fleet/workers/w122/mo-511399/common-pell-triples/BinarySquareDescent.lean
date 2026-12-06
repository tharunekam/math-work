import Mathlib.Tactic

namespace W122.BinarySquareDescent

theorem parameter_norm (a h : ℤ) :
    (2 * a * h ^ 2 + 1) ^ 2 - h ^ 2 * a * (4 * (a * h ^ 2 + 1)) = 1 := by
  ring

theorem reverse_norm (a h x : ℤ) :
    (1 + a * x) * (1 + 4 * (a * h ^ 2 + 1) * x) -
      (a * x) * (a * x + 1) * (2 * h) ^ 2 = (a * x + 1) * (4 * x + 1) := by
  ring

theorem bounded_seed_gap (a h x : ℤ) :
    let u := 1 + a * x
    let k := 4 * h ^ 2 - 4 * x - 1
    (8 * h ^ 2 * u - k) ^ 2 -
      16 * h ^ 2 * ((1 + a * x) * (1 + 4 * (a * h ^ 2 + 1) * x)) = k ^ 2 := by
  dsimp
  ring

theorem regular_index_discriminant (h j : ℤ) :
    (4 * h * j + 2 * h + 1) ^ 2 - (4 * h ^ 2 + 1) =
      4 * h * (4 * h * j * (j + 1) + 2 * j + 1) := by
  ring

end W122.BinarySquareDescent
