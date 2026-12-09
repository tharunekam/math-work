import Mathlib

namespace Fleet661

theorem primitive_quotient_bezout_cancel {R : Type*} [CommRing R]
    (a b d : R) (h : IsCoprime a b) (hd : a ∣ b * d) : a ∣ d := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨z, hz⟩ := hd
  refine ⟨x * d + y * z, ?_⟩
  calc
    d = (x * a + y * b) * d := by rw [hxy, one_mul]
    _ = x * a * d + y * (b * d) := by ring
    _ = a * (x * d + y * z) := by rw [hz]; ring

theorem quotient_cell_sum_lower (m l r s : ℝ) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hm : r ≤ m) (hl : s ≤ l) :
    m * s ≤ m * s + l * r - r * s ∧
    l * r ≤ m * s + l * r - r * s := by
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr hm)]

theorem quotient_cell_sum_factor (m l r s : ℤ) :
    m * s + l * r - r * s = m * l - (m - r) * (l - s) := by ring

end Fleet661
