import Mathlib

namespace E138Regularity.Cubic

/-- The integer pieces of length below the quarter power consume at most
one quarter of the total correlation. The window-grid bound is 6W+6. -/
theorem total_small_cost {L W η : ℝ} (hL : 1 ≤ L) (hW : W ≤ L^(1/2:ℝ))
    (reserve : 48 ≤ η * L^(1/4:ℝ)) :
    (6*W+6) * L^(1/4:ℝ) ≤ η*L/4 := by
  let s := L^(1/4:ℝ)
  have L0 := zero_le_one.trans hL
  have hs : 1 ≤ s := Real.one_le_rpow hL (by norm_num)
  have half : s^2 = L^(1/2:ℝ) := by
    calc s^2 = (L^(1/4:ℝ))^((2:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
         _ = L^((1/4:ℝ)*2) := (Real.rpow_mul L0 _ _).symm
         _ = _ := by norm_num
  have fourth : s^4 = L := by
    calc s^4 = (L^(1/4:ℝ))^((4:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
         _ = L^((1/4:ℝ)*4) := (Real.rpow_mul L0 _ _).symm
         _ = L := by norm_num
  have hlen : W ≤ s^2 := hW.trans_eq half.symm
  have sqone : 1 ≤ s^2 := one_le_pow₀ hs
  have spare : 48 ≤ η*s := reserve
  change (6*W+6)*s ≤ η*L/4
  calc
    _ ≤ (12*s^2)*s := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hs)
    _ = 12*s^3 := by ring
    _ ≤ (η*s/4)*s^3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (zero_le_one.trans hs) _)
    _ = η*L/4 := by rw [← fourth]; ring

/-- Taking the quarter power for a retained piece and the degree-two phase
freezing power has the product exponent, with no additional integer losses. -/
theorem large_cell_length {L m n : ℝ} (hL : 0 ≤ L) (hm : L^(1/4:ℝ) ≤ m)
    (freeze : m^((1:ℝ)/(2:ℝ)^64) ≤ n) :
    L^((1:ℝ)/(4*(2:ℝ)^64)) ≤ n := by
  have he : (1/4:ℝ)*(1/(2:ℝ)^64) = 1/(4*(2:ℝ)^64) := by
    rw [div_mul_div_comm,one_mul]
  rw [← he,Real.rpow_mul hL]
  exact (Real.rpow_le_rpow (Real.rpow_nonneg hL _) hm (by positivity)).trans freeze

end E138Regularity.Cubic
