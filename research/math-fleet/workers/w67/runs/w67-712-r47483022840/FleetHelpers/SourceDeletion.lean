import Mathlib

namespace FleetHelpers.SourceDeletion

theorem retained_residual {t t' u u' : ℝ} (hloss : u - u' ≤ t-t') :
    max (t' - u') 0 ≤ max (t-u) 0 := by
  exact max_le_max_right 0 (by linarith)

theorem four_fifths (t : ℝ) (ht : 0 ≤ t) : t^3 ≤ 2 * (4*t/5)^3 := by
  have h : 0 ≤ t^3 := pow_nonneg ht 3
  nlinarith only [h]

theorem source_repair {p w h price floor endpoint : ℝ} (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hc : price * h ≤ 8 * floor) :
    price * h * w * p ≤
      8 * endpoint * w * p + 8 * max (floor-endpoint) 0 * w * p := by
  have hf : floor ≤ endpoint + max (floor-endpoint) 0 := by
    linarith [le_max_left (floor-endpoint) (0 : ℝ)]
  have hh : price*h ≤ 8 * (endpoint + max (floor-endpoint) 0) := by linarith
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hw) hp
  linarith

theorem unique_source_first_moment {x M Z P : ℝ}
    (hx : 1/5 ≤ x) (hM : 0 ≤ M)
    (hP : 19/200 < P) (hu : P ≤ (3/5-x)*M) (hstat : 8*M ≤ 6*Z) :
    19/60 < Z := by
  have h := mul_le_mul_of_nonneg_right (show 3/5-x ≤ 2/5 by linarith) hM
  linarith

theorem two_sources_excluded {ZA ZB : ℝ}
    (hA : 19/60 < ZA) (hB : 19/60 < ZB) (hrad : ZA+ZB < 1/2) : False := by
  linarith

end FleetHelpers.SourceDeletion
