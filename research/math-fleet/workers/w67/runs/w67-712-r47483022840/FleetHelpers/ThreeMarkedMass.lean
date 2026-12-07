import Mathlib

namespace FleetHelpers.ThreeMarkedMass

theorem combine_balances (a b d : ℝ) (hs : a+b ≤ 1/2)
    (hm : a ≤ 2*b-(3/2)*d) : a ≤ 1/3-d/2 := by linarith

theorem deficit_cap (r i m : ℝ) (hm : 0 ≤ m) (hs : 8*m = 6*i-3*r^2) :
    r^2 ≤ 2*i := by linarith

theorem isolated_moment (a other bound : ℝ) (he : a + other ≥ bound) :
    bound - other ≤ a := by linarith

theorem quadratic_maximum (r : ℝ) : 2*r-(3/2)*r^2 ≤ 2/3 := by
  nlinarith [sq_nonneg (r-2/3)]

theorem local_face_budget (x y z all : ℝ) (hz : 0 ≤ z) (h : x*y + z ≤ all) : 8*x*y ≤ 8*all := by
  nlinarith

theorem high_singleton (part singleton rowSum threshold : ℝ)
    (ha : threshold < part) (hh : part ≤ singleton + rowSum)
    (hr : rowSum ≤ 2) : threshold - 2 < singleton := by linarith

end FleetHelpers.ThreeMarkedMass
