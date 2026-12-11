import Mathlib

namespace Fleet661

theorem reciprocalProjection_norm (x y : ℤ) :
    (x + y)^2 + (x - y)^2 = 2 * (x^2 + y^2) := by ring

theorem reciprocalProjection_sameU (x y x' y' : ℤ)
    (hu : x + y = x' + y')
    (hn : x^2 + y^2 = x'^2 + y'^2) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have hv : (x - y)^2 = (x' - y')^2 := by
    nlinarith [reciprocalProjection_norm x y, reciprocalProjection_norm x' y']
  have hf : ((x - y) - (x' - y')) * ((x - y) + (x' - y')) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hf with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem reciprocalProjection_digit_unique (m u v k : ℤ)
    (hm : 5 ≤ m) (hu : -2 ≤ u ∧ u ≤ 2) (hv : -2 ≤ v ∧ v ≤ 2)
    (h : u - v = m*k) : u = v := by
  by_cases hk : k = 0
  · simp [hk] at h
    linarith
  · have hsign : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hsign with hk' | hk'
    · nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ -1-k by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ k-1 by omega)]

theorem reciprocalProjection_binaryNorm (x y : ℤ)
    (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    x^2+y^2 = 0 ∨ x^2+y^2 = 1 ∨ x^2+y^2 = 2 := by
  interval_cases x <;> interval_cases y <;> norm_num

end Fleet661
