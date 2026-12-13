import Mathlib

namespace FleetHelpers.OccupancySelectedClockExactRelative

def geo (s : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => s * (1 + geo s n)

theorem geo_identity (s : ℚ) (n : ℕ) :
    (1-s) * geo s n = s * (1-s^n) := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
      simp only [geo, pow_succ]
      calc
        (1-s) * (s * (1 + geo s n)) =
            s * ((1-s) + (1-s) * geo s n) := by ring
        _ = _ := by rw [ih]; ring

theorem geo_upper (C : ℚ) (_hC : 0 ≤ C) (h1 : C ≤ 1) (n : ℕ) :
    C * geo (1-C) n ≤ 1-C := by
  have hp : 0 ≤ (1-C)^n := pow_nonneg (sub_nonneg.mpr h1) _
  calc
    C * geo (1-C) n = (1-C) * (1-(1-C)^n) := by
      simpa only [sub_sub_cancel] using geo_identity (1-C) n
    _ ≤ 1-C := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hp]

theorem directed_cross (C R c r : ℚ)
    (hC : 0 ≤ C) (hCc : C ≤ c) (hc : c ≤ 1)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hR : R ≤ 1) :
    (r^2 * (1-c)) * (C * (1-R)^2) ≤
      (R^2 * (1-C)) * (c * (1-r)^2) := by
  have hR0 : 0 ≤ R := hr.trans hrR
  have h1 : r^2 ≤ R^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (add_nonneg hR0 hr)]
  have h2 : (1-R)^2 ≤ (1-r)^2 := by
    have hsum : 0 ≤ (1-r)+(1-R) :=
      add_nonneg (sub_nonneg.mpr (hrR.trans hR)) (sub_nonneg.mpr hR)
    nlinarith [mul_nonneg (sub_nonneg.mpr hrR) hsum]
  have ha : r^2 * (1-c) ≤ R^2 * (1-C) :=
    mul_le_mul h1 (sub_le_sub_left hCc 1) (sub_nonneg.mpr hc) (sq_nonneg R)
  have hb : C * (1-R)^2 ≤ c * (1-r)^2 :=
    mul_le_mul hCc h2 (sq_nonneg (1-R)) (hC.trans hCc)
  exact mul_le_mul ha hb (mul_nonneg hC (sq_nonneg (1-R)))
    (mul_nonneg (sq_nonneg R) (sub_nonneg.mpr (hCc.trans hc)))

theorem exact_rank14_gap5_gain :
    (997680192473585119127662551635 : ℚ)/10^30 <
      997680192473585146490794058897/10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031112847251657030893 : ℚ)/10^30 <
      999165554031112861604290063654/10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockExactRelative
