import Mathlib

namespace SquarePyramidal8782

def tangentValue {R : Type*} [CommRing R] (a b c x y z : R) : R :=
  (3*a^2-1)*(x-a) + (3*b^2-1)*(y-b) + (3*c^2-1)*(z-c)

theorem tangent_mod_two :
    ∀ a b c : ZMod 2, tangentValue a b c 1 1 1 = 1 + a + b + c := by
  decide +kernel

theorem odd_target_off_tangent {a b c x y z : ℤ}
    (hx : (x : ZMod 2) = 1) (hy : (y : ZMod 2) = 1) (hz : (z : ZMod 2) = 1)
    (hseed : (1 : ZMod 2) + a + b + c ≠ 0) :
    tangentValue a b c x y z ≠ 0 := by
  intro h
  have hm : tangentValue (a : ZMod 2) (b : ZMod 2) (c : ZMod 2) x y z = 0 := by
    simpa [tangentValue] using congrArg (Int.castRingHom (ZMod 2)) h
  rw [hx, hy, hz, tangent_mod_two] at hm
  exact hseed hm

theorem new_integral_seed_tangent {x y z : ℤ} (hx : (x : ZMod 2) = 1)
    (hy : (y : ZMod 2) = 1) (hz : (z : ZMod 2) = 1) :
    tangentValue (-519610) (-359882) 571748 x y z ≠ 0 := by
  apply odd_target_off_tangent hx hy hz
  decide +kernel

end SquarePyramidal8782

#print axioms SquarePyramidal8782.odd_target_off_tangent
#print axioms SquarePyramidal8782.new_integral_seed_tangent
