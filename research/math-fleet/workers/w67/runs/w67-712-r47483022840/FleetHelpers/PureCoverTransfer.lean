import Mathlib

namespace FleetHelpers.PureCoverTransfer

theorem stronger_row (K s c : ℝ) (hK : 0 ≤ K) (hs : 0 ≤ s) :
    (K-K^2/12)*s^2 ≤ 3*(max (s-c) 0)^2+K*s*c := by
  by_cases h : c ≤ s
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [sq_nonneg (c-(1-K/6)*s)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    have ht := mul_nonneg (mul_nonneg hK hs) (sub_nonneg.mpr (le_of_not_ge h))
    nlinarith only [ht,sq_nonneg (K*s)]

theorem quarter_prefix (S X loss : ℝ) (hs : 3/4 ≤ S) (hX : S-X ≤ loss)
    (hl : 0 ≤ loss) (hsquare : loss^2 < S/3) : 1/4 < X := by
  have hprod := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ S-1/12 by linarith only [hs])
  by_contra! h
  have hc : S-1/4 ≤ loss := by linarith only [hX,h]
  have hn : 0 ≤ S-1/4 := by linarith only [hs]
  have hsq := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hl hn)
  nlinarith only [hsquare,hprod,hsq]

theorem finite_repair (A X extra : ℝ) (ha : 0 < A) (hcap : A ≤ 39/2)
    (hx : 1/4 < X) (hc : (104/147)*X^2 ≤ A*extra) : 1/441 < extra := by
  have hp := mul_pos (sub_pos.mpr hx) (show 0 < X+1/4 by linarith only [hx])
  by_contra! h
  have ht := mul_le_mul_of_nonneg_left h ha.le
  nlinarith only [hp,hc,ht,hcap]

theorem mixed_fraction (Ma Mb Ca Cb r s q : ℝ) (hr : 1 < r) (hs : 1 < s)
    (hq : (r+s-2)*q=r*s-1) (ha : Ca ≤ Ma+s*Mb) (hb : Cb ≤ Mb+r*Ma) :
    min Ca Cb ≤ q*(Ma+Mb) := by
  by_contra hn
  have h : q*(Ma+Mb)<min Ca Cb := lt_of_not_ge hn
  have hCa : q*(Ma+Mb)<Ca := lt_of_lt_of_le h (min_le_left _ _)
  have hCb : q*(Ma+Mb)<Cb := lt_of_lt_of_le h (min_le_right _ _)
  have hhA := mul_lt_mul_of_pos_left (lt_of_lt_of_le hCa ha) (sub_pos.mpr hr)
  have hhB := mul_lt_mul_of_pos_left (lt_of_lt_of_le hCb hb) (sub_pos.mpr hs)
  have hsum := congrArg (fun z : ℝ => z*(Ma+Mb)) hq
  dsimp only at hsum
  nlinarith only [hhA,hhB,hsum]

theorem inverse_cubic (B W Ma Mb D C addCost : ℝ) (hB : 0 ≤ B)
    (ha : 0 ≤ Ma) (hb : 0 ≤ Mb) (hadd : 0 ≤ addCost)
    (hW : 2*W ≤ B^2) (hPure : 2 ≤ 3*D+6*C)
    (hMixed : 3*D+8*(Ma+Mb)<1) (hCost : C ≤ Mb+addCost)
    (hSquare : addCost^2 ≤ B*W*Ma) :
    1 < 18*B^3*Ma := by
  have hgap : 1/6 < addCost := by linarith only [hPure,hMixed,hCost,ha,hb]
  have hpos := mul_pos (sub_pos.mpr hgap) (show 0 < addCost+1/6 by linarith only [hadd])
  have hw := mul_le_mul_of_nonneg_left hW (mul_nonneg hB ha)
  nlinarith only [hpos,hSquare,hw]

end FleetHelpers.PureCoverTransfer
