import OMAStatements.S_oeis_a085807
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MathFleet.W853

theorem orphan_deficit_at_most_quarter (s R Z t : ℝ)
    (hs : 0 ≤ s) (hm : 2*s ≤ 1) (hRs : (1-s)*R ≤ s)
    (hZ : 0 < Z) (hZR : 2*R+(1-2*s) ≤ Z) (ht : t ≤ s^2) :
    2*R/Z - 2*s + t ≤ 1/4 := by
  have hslack : 0 ≤ 1-2*s := sub_nonneg.mpr hm
  have hd : 0 < 1-s+2*s^2 := by nlinarith only [hm, sq_nonneg s]
  have h1 := mul_le_mul_of_nonneg_left hRs hslack
  have h2 := mul_le_mul_of_nonneg_left hZR (show 0 ≤ 2*s by linarith only [hs])
  have hdiv : 2*R/Z ≤ 2*s/(1-s+2*s^2) := by
    apply (div_le_div_iff₀ hZ hd).2
    nlinarith only [h1, h2]
  have hpol : 0 ≤ 1+3*s-2*s^2 := by
    nlinarith only [hs, mul_nonneg hs hslack]
  have h4 := mul_nonneg (sq_nonneg (1-2*s)) hpol
  have hlast : 2*s/(1-s+2*s^2) ≤ 1/4 + 2*s - s^2 := by
    apply (div_le_iff₀ hd).2
    nlinarith only [h4]
  linarith only [hdiv, hlast, ht]

end MathFleet.W853
