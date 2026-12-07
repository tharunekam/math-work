import Mathlib

namespace FleetHelpers.RowDispersion

theorem factored {x y g : ℝ}
    (h : 8*x*y ≤ 8*g+3*x*(x+y)) :
    ((x+y)+(x-y))*((x+y)-4*(x-y)) ≤ 16*g := by
  nlinarith only [h]

theorem difference_bound {d w g : ℝ} (hw : 0 ≤ w) (hg : 0 ≤ g)
    (h : (d+w)*(d-4*w) ≤ 16*g) : d ≤ 4*w+4*Real.sqrt g := by
  by_cases hb : d ≤ 4*w
  · linarith [Real.sqrt_nonneg g]
  · have hd : 0 ≤ d-4*w := by linarith
    have hprod := mul_nonneg hw hd
    have hs := Real.sq_sqrt hg
    have hsq : (d-4*w)^2 ≤ (4*Real.sqrt g)^2 := by nlinarith only [h,hprod,hs]
    have hm : d-4*w ≤ 4*Real.sqrt g := by
      by_contra! hn
      have hp := mul_pos (sub_pos.mpr hn)
        (show 0 < d-4*w+4*Real.sqrt g by linarith [Real.sqrt_nonneg g])
      nlinarith only [hsq,hp]
    linarith

theorem variance_root {t v g : ℝ} (hg : 0 ≤ g)
    (h : t^2 ≤ 3*t*v+4*v^2+32*g) :
    2*t ≤ 3*v+Real.sqrt (25*v^2+128*g) := by
  have hn : 0 ≤ 25*v^2+128*g := by positivity
  have hs := Real.sq_sqrt hn
  by_contra! he
  have hp := mul_pos (show 0 < (2*t-3*v)-Real.sqrt (25*v^2+128*g) by linarith)
    (show 0 < 2*t-3*v+Real.sqrt (25*v^2+128*g) by linarith [Real.sqrt_nonneg (25*v^2+128*g)])
  nlinarith only [h,hs,hp]

end FleetHelpers.RowDispersion
