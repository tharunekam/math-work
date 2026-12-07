import Mathlib

namespace FleetHelpers.TerminalHeavyMask

theorem residual_slack {r p t : ℝ} (ht : 0 < t) (h : r^2 ≤ 2*t*p) :
    r-p ≤ t/2 := by
  by_contra! hn
  have hp := mul_pos ht (sub_pos.mpr hn)
  nlinarith only [hp,h,sq_nonneg (r-t)]

theorem receiver_budget {x rx ry px py g t : ℝ} (hx : 0 ≤ x)
    (he : py = px-rx+ry) (hs : ry-py ≤ t/2) (hg : g ≤ 3*x*rx/4) :
    g-x*px ≤ x*(t/2-rx/4) := by
  have hh : rx-px ≤ t/2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hh hx
  nlinarith

theorem payer_budget {x rx px py g : ℝ} (hx : x ≤ 1)
    (hpx : 0 ≤ px) (hpy : 0 ≤ py) (hp : px ≤ 3*rx/4)
    (hg : g ≤ 3*px*(1-x)/4) : g-px*py ≤ 9*(1-x)*rx/16 := by
  have hm := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx)
  nlinarith [mul_nonneg hpx hpy]

theorem unseen_charge {w s g1 gx px py x t rx : ℝ} (hx : x ≤ 3/5)
    (hm : w*s ≤ (g1-x*px)+(gx-px*py))
    (h1 : g1-x*px ≤ x*(t/2-rx/4)) (h2 : gx-px*py ≤ 9*(1-x)*rx/16)
    (hr : rx ≤ 2*t) : w*s ≤ 9*(1-x)*t/8 := by
  have hpos : 0 ≤ 9-13*x := by linarith
  have hp := mul_le_mul_of_nonneg_left hr hpos
  nlinarith only [hm,h1,h2,hp]

theorem minimum_gap {x y : ℝ} (hx : 6/11 ≤ x) (hy : 10/11 ≤ y) (hy' : y ≤ 1) :
    139/46464 ≤ (11/72)*(11/16+x-y) - (9/8)*(1-x)*(1-y) := by
  have ha := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ (11/72 : ℝ)+9*(1-y)/8 by linarith)
  have hb := mul_nonneg (sub_nonneg.mpr hy)
    (show 0 ≤ (45/88 : ℝ)-11/72 by norm_num)
  nlinarith only [ha,hb]

theorem impossible {w s x y : ℝ} (hw : 11/72 < w) (hx : 6/11 ≤ x)
    (hy : 10/11 ≤ y) (hy' : y ≤ 1) (hs : 11/16+x-y < s)
    (hq : w*s ≤ 9*(1-x)*(1-y)/8) : False := by
  have hpos : 0 < s := by linarith
  have hc : (11/72)*(11/16+x-y) < w*s := calc
    (11/72)*(11/16+x-y) < (11/72)*s :=
      mul_lt_mul_of_pos_left hs (by norm_num)
    _ ≤ w*s := mul_le_mul_of_nonneg_right (le_of_lt hw) (le_of_lt hpos)
  nlinarith only [hc,hq,minimum_gap hx hy hy']

end FleetHelpers.TerminalHeavyMask
