import Mathlib

namespace Fleet661Sidon

-- Scalar interface used in the weighted merging argument.
theorem merge_diagonal_max {m a b c d e : ℝ}
    (ha : a ≤ m) (hb : b ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : e ≤ max a b + c + d) :
    max m e ≤ m + c + d := by
  have hmax : max a b ≤ m := max_le ha hb
  apply max_le
  · linarith
  · linarith

theorem merge_total_bound {m a b c d e f g h : ℝ}
    (ha : a ≤ m) (hb : b ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : e ≤ max a b + c + d) (hf : f ≤ g + h) :
    max m e + f ≤ m + c + d + g + h := by
  have hm := merge_diagonal_max ha hb hc hd he
  linarith

-- The lower-rate recurrence only needs this nonnegative scalar estimate.
theorem four_symbol_offdiag_step (o z₂ z₄ : ℕ) :
    7 * o ≤ 7 * o + 10 * z₂ + 12 * z₄ := by omega

theorem four_symbol_two_step (o z₂ z₄ : ℕ) :
    59 * o ≤ 7 * (7 * o + 10 * z₂ + 12 * z₄) + 10 * o + 12 * (z₂ + z₄) := by omega

-- Characteristic equations and exact bracket signs for the transfer matrices.
theorem ternary_charpoly_bracket :
    (390 : ℚ)^4 - 400 * 390^3 + 10000 * 390^2 - 2000000 * 390 -
        200000000 < 0 ∧
    0 < (392 : ℚ)^4 - 400 * 392^3 + 10000 * 392^2 - 2000000 * 392 -
        200000000 := by norm_num

theorem quaternary_charpoly_bracket :
    (838 : ℚ)^3 - 800 * 838^2 - 30000 * 838 - 2000000 < 0 ∧
    0 < (839 : ℚ)^3 - 800 * 839^2 - 30000 * 839 - 2000000 := by norm_num

end Fleet661Sidon
