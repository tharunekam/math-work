import Mathlib

namespace Fleet661

/-- A primitive cubic-root difference has constant sixth power.
The assumption is polynomial, so this also holds in finite fields. -/
theorem cube_root_difference_pow_six {R : Type*} [CommRing R]
    (w : R) (h : w ^ 2 + w + 1 = 0) :
    (1 - w) ^ 6 = -27 := by
  have h2 : (1 - w) ^ 2 = -3 * w := by linear_combination h
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * h
  calc
    (1 - w) ^ 6 = ((1 - w) ^ 2) ^ 3 := by ring
    _ = (-3 * w) ^ 3 := by rw [h2]
    _ = -27 * w ^ 3 := by ring
    _ = -27 := by rw [h3, mul_one]

/-- Equal products and equal nonzero sixth powers in one factor
force equality of the sixth powers in the complementary factor. -/
theorem complementary_pow_six_eq {K : Type*} [Field K]
    (a b c d : K) (h : a * b = c * d)
    (hpow : a ^ 6 = c ^ 6) (ha : a ≠ 0) :
    b ^ 6 = d ^ 6 := by
  have hp : a ^ 6 * b ^ 6 = a ^ 6 * d ^ 6 := by
    calc
      a ^ 6 * b ^ 6 = (a * b) ^ 6 := by ring
      _ = (c * d) ^ 6 := by rw [h]
      _ = c ^ 6 * d ^ 6 := by ring
      _ = a ^ 6 * d ^ 6 := by rw [hpow]
  exact mul_left_cancel₀ (pow_ne_zero 6 ha) hp

end Fleet661
