import Mathlib

namespace FleetHelpers.AtomTradeoff

noncomputable def lower (K r : ℝ) : ℝ :=
  let g := K/2 - K^2/12
  K/2-K^2/36 + g*(1-K/6)/r + (K^2/144+g*(K-g)/12)/r^2

theorem moment_lower (K r v₂ v₃ mixed : ℝ)
    (h2 : 1/r ≤ v₂) (h3 : 1/r^2 ≤ v₃) (hM : 0 ≤ mixed)
    (hk : 0 ≤ K) (h6 : K ≤ 6) :
    lower K r ≤ K/2-K^2/36 + (K/2-K^2/12)*(1-K/6)*v₂ +
      (K^2/144+(K/2-K^2/12)*(K-(K/2-K^2/12))/12)*v₃ +
      K*(K/2-K^2/12)/6*mixed := by
  let g := K/2-K^2/12
  have hg : 0 ≤ g := by
    dsimp [g]
    nlinarith only [mul_nonneg hk (sub_nonneg.mpr h6)]
  have hkg : 0 ≤ K - g := by dsimp [g]; nlinarith only [sq_nonneg K, hk]
  have h1 : 0 ≤ 1 - K/6 := by linarith
  have hA := mul_le_mul_of_nonneg_left h2 (mul_nonneg hg h1)
  have hB := mul_le_mul_of_nonneg_left h3
    (add_nonneg (div_nonneg (sq_nonneg K) (by norm_num : (0 : ℝ) ≤ 144))
      (div_nonneg (mul_nonneg hg hkg) (by norm_num : (0 : ℝ) ≤ 12)))
  have hC := mul_nonneg (div_nonneg (mul_nonneg hk hg) (by norm_num : (0 : ℝ) ≤ 6)) hM
  dsimp [lower, g] at *
  simp only [div_eq_mul_inv, one_mul] at *
  linarith

theorem floor_4 : lower (8*(1/4 : ℝ)) 4 - 1 = (11/1728 : ℝ) := by norm_num [lower]

theorem floor_9 : lower (8*(27/100 : ℝ)) 9 - 1 = (1557/1562500 : ℝ) := by norm_num [lower]

theorem floor_12 : lower (8*(11/40 : ℝ)) 12 - 1 = (491999/155520000 : ℝ) := by norm_num [lower]

theorem floor_20 : lower (8*(7/25 : ℝ)) 20 - 1 = (771521/263671875 : ℝ) := by norm_num [lower]

theorem floor_28 : lower (8*(9/32 : ℝ)) 28 - 1 = (2957/12845056 : ℝ) := by norm_num [lower]

theorem floor_120 : lower (8*(2/7 : ℝ)) 120 - 1 = (20291/14586075 : ℝ) := by norm_num [lower]

end FleetHelpers.AtomTradeoff
