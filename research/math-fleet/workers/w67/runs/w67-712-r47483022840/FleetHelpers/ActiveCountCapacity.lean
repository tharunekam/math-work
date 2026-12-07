import Mathlib

namespace FleetHelpers.ActiveCountCapacity

theorem deficiency (k mass singleton nonsingle : ℝ)
    (hs : mass = singleton+nonsingle) (hcap : singleton+2*nonsingle ≤ k) :
    nonsingle ≤ k-mass ∧ k-singleton ≤ 2*(k-mass) := by
  constructor <;> linarith

theorem pair_middle (x y e : ℝ) (hx : 3/4 < x) (hy : 3/4 < y)
    (he : e ≤ 2) : ¬ 8*min x y ≤ 3*e := by
  have hmin : 3/4 < min x y := lt_min hx hy
  linarith

theorem heavy_capacity (v h l n g : ℝ) (hv : v = h+l)
    (hm : v = g+n) (hc : n ≤ l) : h ≤ g := by linarith

theorem six_gap (k h vh v g : ℝ) (hh : h ≤ 4*vh+1)
    (hl : k-h ≤ 2*(v-vh)) (hp : vh ≤ g) (hv : v ≤ 2*g) :
    k ≤ 1+6*g := by linarith

theorem mass_gap (y g : ℝ) (hy : 1-g ≤ y) (hg : g < 1/4)
    (hh : 5*y ≤ 3*(1+g)) : False := by linarith

theorem many_unmarked (r g : ℝ)
    (hh : (r-1)*(1-3*g/8) ≤ 2*g) : 8*(r-1) ≤ (16+3*(r-1))*g := by
  nlinarith

theorem five_unmarked (r g : ℝ) (hr : 5 ≤ r)
    (h : 8*(r-1) ≤ (16+3*(r-1))*g) : 1 ≤ g := by
  by_contra hn
  have hp := mul_pos (show 0 < 16+3*(r-1) by linarith) (show 0 < 1-g by linarith)
  nlinarith

end FleetHelpers.ActiveCountCapacity
