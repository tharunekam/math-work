import Mathlib

namespace FleetHelpers.SixActiveTerminal

theorem singleton_price (x y : ℝ) (hs : 6/5 < x+y) (hh : 8*x ≤ 3*y) :
    4/5 < y := by linarith

theorem small_partner (p y : ℝ) (_hp : 0 ≤ p) (hy : 4/5 < y)
    (hb : 4*p*y ≤ 1) : p < 5/16 := by
  by_contra h
  have hp' : 0 < p := by linarith
  have hbad := mul_pos hp' (show 0 < y-4/5 by linarith)
  nlinarith

theorem final_mass (a x y z w : ℝ) (hy : y ≤ 1) (hh : 8*x ≤ 3*y)
    (hz : z < 5/16) (hw : w < 5/16) (ha : a ≤ 1+x+z+w) :
    a < 2 := by linarith

theorem separated_mass (a x y z w : ℝ) (hy : y ≤ 1)
    (hs : 6/5 < x+y) (hh : 8*x ≤ 3*(x+y+1/10))
    (hz : 4*y*z ≤ 1) (hw : 4*y*w ≤ 1) (ha : a ≤ 1+x+z+w) :
    a < 11/5 := by
  have hyl : 7/10 < y := by linarith
  have hy0 : 0 < y := by linarith
  have hcurve := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ y-7/10 by linarith) (show 30*y-36 ≤ 0 by linarith)
  have hprice := mul_nonneg (show 0 ≤ 3*y+3/10-5*x by linarith) hy0.le
  by_contra hf
  have hmass := mul_nonneg (show 0 ≤ x+z+w-6/5 by linarith) hy0.le
  nlinarith

end FleetHelpers.SixActiveTerminal
