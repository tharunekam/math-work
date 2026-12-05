import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace Erdos41.PairWeightedHorizon

/-- The AM-GM charge of a full pair row to its four individual vertices. -/
theorem pair_budget (p q a b c d : ℝ)
    (hp : 2*p^2 = a+b) (hq : 2*q^2 = c+d) :
    4*p*q ≤ a+b+c+d := by
  nlinarith [sq_nonneg (p-q)]

theorem integral_lower_rational :
    (1544/1000 : ℚ) < (4/3 : ℚ)*(113/105)^2 := by norm_num

theorem kernel_lower_square : (76/25 : ℚ)^2 < 8*(113/105 : ℚ)^2 := by norm_num

/-- The lower energy test after replacing the elliptic integral coefficient by 3. -/
theorem separated_energy (D U H : ℝ) (hu : 0 ≤ U)
    (lower : (3*U-9)^2 ≤ D*H*(1+3*U)) :
    3*U-19 < D*H := by
  by_contra! h
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 1+3*U by linarith)
  nlinarith

theorem unit_horizon_separation (U H : ℝ) (hu : 29*(56/81 : ℝ) ≤ U)
    (upper : H < 2*U+1) (lower : (3*U-9)^2 ≤ H*(1+3*U)) : False := by
  have hl := separated_energy 1 U H (by linarith) (by simpa using lower)
  linarith

theorem hundred_and_one_horizon_separation (U H : ℝ) (hu : 30*(56/81 : ℝ) ≤ U)
    (upper : H < 2*U+1) (lower : (3*U-9)^2 ≤ (101/100 : ℝ)*H*(1+3*U)) : False := by
  have hl := separated_energy (101/100) U H (by linarith) lower
  linarith

theorem three_halves_horizon_separation (U H : ℝ) (hu : 270 ≤ U)
    (upper : H < 2*U+1)
    (lower : ((76/25 : ℝ)*U-9)^2 ≤ (3/2 : ℝ)*H*(1+3*U)) : False := by
  have hp : 0 < 1+3*U := by linarith
  have hm := mul_lt_mul_of_pos_right
    (show (3/2 : ℝ)*H < (3/2 : ℝ)*(2*U+1) by linarith) hp
  nlinarith [sq_nonneg (U-270)]

end Erdos41.PairWeightedHorizon

#print axioms Erdos41.PairWeightedHorizon.pair_budget
#print axioms Erdos41.PairWeightedHorizon.unit_horizon_separation
#print axioms Erdos41.PairWeightedHorizon.hundred_and_one_horizon_separation
#print axioms Erdos41.PairWeightedHorizon.three_halves_horizon_separation
