import Mathlib

namespace FleetHelpers.OccupancySelectedClockBetaCurvature

theorem beta_moment (j : ℕ) :
    16^j * (2*j+1) * (2*j+3) ≤ 3*81^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hs : 16*(2*j+5) ≤ 81*(2*j+1) := by omega
    calc
      16^(j+1)*(2*(j+1)+1)*(2*(j+1)+3) =
          (16^j*(2*j+3))*(16*(2*j+5)) := by
        rw [pow_succ]
        ring
      _ ≤ (16^j*(2*j+3))*(81*(2*j+1)) := Nat.mul_le_mul_left _ hs
      _ = 81*(16^j*(2*j+1)*(2*j+3)) := by ring
      _ ≤ 81*(3*81^j) := Nat.mul_le_mul_left _ ih
      _ = 3*81^(j+1) := by
        rw [pow_succ]
        ring

theorem second_order_step (a b c d e : ℝ) (hc : 0 ≤ c) (he : 0 ≤ e) :
    a*d + (a*e+b*d) + (b*e+c*d) ≤ (a+b+c)*(d+e) := by
  nlinarith [mul_nonneg hc he]

theorem exact_rank14_gap5_gain :
    (997680192473580565420900170471 : ℚ) / 10^30 <
      997680192473581040874335128283 / 10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031109250572977028674 : ℚ) / 10^30 <
      999165554031109681203324465971 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockBetaCurvature
