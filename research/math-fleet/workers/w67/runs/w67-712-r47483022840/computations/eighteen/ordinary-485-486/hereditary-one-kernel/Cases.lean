prelude
import BinaryCubic

namespace FleetHelpers.HereditaryOne
open FleetHelpers.BinaryCubic

theorem scale (a b c d h x y : Int) :
    bin (a*h*h*h) (b*h*h) (c*h) d x (h*y) = (h*h*h)*bin a b c d x y := by
  unfold bin
  simp only [Int.mul_add,Int.mul_comm,Int.mul_left_comm]

theorem descaling (a b c d h : Int) (hp : 0<h)
    (cert : ∀ x y : Int, 0 ≤ x → 0 ≤ y → 0 ≤ bin (a*h*h*h) (b*h*h) (c*h) d x y) :
    ∀ x y : Int, 0 ≤ x → 0 ≤ y → 0 ≤ bin a b c d x y := by
  intro x y hx hy
  have f := cert x (h*y) hx (Int.mul_nonneg (by omega) hy)
  rw [scale] at f
  by_cases good : 0 ≤ bin a b c d x y
  · exact good
  · have bad := Int.mul_neg_of_pos_of_neg (Int.mul_pos (Int.mul_pos hp hp) hp)
        (show bin a b c d x y<0 by omega)
    omega

theorem row00 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (95) (194) (383) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row01 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (86) (167) (329) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row02 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (77) (140) (275) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row03 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (68) (113) (221) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row04 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (59) (86) (167) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row05 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (50) (59) (113) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row06 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (41) (32) (59) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row07 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (32) (5) (5) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row08 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (23) (-4) (32) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row09 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (14) (-13) (59) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row10 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (5) (-22) (86) x y := by
  refine descaling _ _ _ _ 2 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row11 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (-4) (23) (356) x y := by
  refine descaling _ _ _ _ 1 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row12 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (-13) (212) (1274) x y := by
  refine descaling _ _ _ _ 3 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row13 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (-22) (401) (2192) x y := by
  refine descaling _ _ _ _ 5 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row14 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (-31) (590) (3110) x y := by
  refine descaling _ _ _ _ 7 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row15 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (-40) (779) (4028) x y := by
  refine descaling _ _ _ _ 8 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row16 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (-49) (968) (4946) x y := by
  refine descaling _ _ _ _ 10 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

theorem row17 (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bin 5 (-58) (1157) (5864) x y := by
  refine descaling _ _ _ _ 12 (by decide) ?_ x y hx hy
  intro u v hu hv
  apply certificate _ _ _ _ u v hu hv <;> decide

end FleetHelpers.HereditaryOne

#print axioms FleetHelpers.HereditaryOne.row00
#print axioms FleetHelpers.HereditaryOne.row01
#print axioms FleetHelpers.HereditaryOne.row02
#print axioms FleetHelpers.HereditaryOne.row03
#print axioms FleetHelpers.HereditaryOne.row04
#print axioms FleetHelpers.HereditaryOne.row05
#print axioms FleetHelpers.HereditaryOne.row06
#print axioms FleetHelpers.HereditaryOne.row07
#print axioms FleetHelpers.HereditaryOne.row08
#print axioms FleetHelpers.HereditaryOne.row09
#print axioms FleetHelpers.HereditaryOne.row10
#print axioms FleetHelpers.HereditaryOne.row11
#print axioms FleetHelpers.HereditaryOne.row12
#print axioms FleetHelpers.HereditaryOne.row13
#print axioms FleetHelpers.HereditaryOne.row14
#print axioms FleetHelpers.HereditaryOne.row15
#print axioms FleetHelpers.HereditaryOne.row16
#print axioms FleetHelpers.HereditaryOne.row17
