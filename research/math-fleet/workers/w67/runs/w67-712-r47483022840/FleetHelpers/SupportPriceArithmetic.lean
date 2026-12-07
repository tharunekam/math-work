import Mathlib

namespace FleetHelpers.SupportPriceArithmetic

theorem two_large_for_small_third {p q tail : ℝ}
    (hp : p ≤ 1) (htail : tail ≤ 3 * (13 / 32))
    (hmass : 8 / 3 ≤ p + q + tail) : 59 / 160 < q := by
  linarith

theorem three_low_price {s : ℝ} (hs : 11 / 12 ≤ s) :
    (43267 / 43200 : ℝ) ≤
      (59 / 20) / 2 - (59 / 20)^2 / 36 -
        ((59 / 20) * s - 8 * s^2 / 3) / 2 := by
  nlinarith [sq_nonneg (s - 11 / 12)]

theorem two_low_price {s : ℝ} (hs : 49 / 96 ≤ s) :
    (115367 / 115200 : ℝ) ≤
      (59 / 20) / 2 - (59 / 20)^2 / 36 -
        ((59 / 20) * s - 4 * s^2) / 2 := by
  nlinarith [sq_nonneg (s - 49 / 96)]

theorem single_penalty (a p : ℝ) :
    p * max 0 (a - 8*p) ≤ a^2 / 32 := by
  by_cases h : 0 ≤ a - 8*p
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (p - a / 16)]
  · rw [max_eq_left (le_of_lt (lt_of_not_ge h))]
    nlinarith [sq_nonneg a]

theorem large_third_price :
    (1 : ℝ) < (13 / 4) / 2 - (13 / 4)^2 / 36 - (13 / 4)^2 / 32 := by
  norm_num

theorem higher_price_margins :
    (1 : ℝ) < 1748269 / 1672119 ∧
      (1 : ℝ) < 38613769 / 38142720 ∧
      (1 : ℝ) < 871955131 / 863968000 := by
  norm_num

end FleetHelpers.SupportPriceArithmetic
