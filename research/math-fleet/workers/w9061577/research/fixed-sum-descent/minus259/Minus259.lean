import Mathlib

namespace W9061577.Minus259

theorem midpoint_divides (j z r : ℤ)
    (h : z^3-z+6*j*r^2 = 210768-2*j^3+2*j) : j ∣ z^3-z-210768 := by
  refine ⟨2-2*j^2-6*r^2, ?_⟩
  linear_combination h

theorem mod_seven : ∀ j z r : ZMod 7, j = 0 →
    z^3-z+6*j*r^2 ≠ 210768-2*j^3+2*j := by decide +kernel

theorem mod_seven_int (j z r : ℤ) (hj : 7 ∣ j) :
    z^3-z+6*j*r^2 ≠ 210768-2*j^3+2*j := by
  obtain ⟨k,rfl⟩ := hj
  intro h
  have h' := congrArg (Int.castRingHom (ZMod 7)) h
  have hk : (((7:ℤ)*k:ℤ) : ZMod 7) = 0 := by push_cast; norm_num
  apply mod_seven (((7:ℤ)*k:ℤ) : ZMod 7) (z : ZMod 7) (r : ZMod 7) hk
  simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat] using h'

def q {R : Type*} [CommRing R] (a b c d e s t : R) : R :=
  a*t^4+b*s*t^3+c*s^2*t^2+d*s^3*t+e*s^4

theorem class1 : ∀ s t : ZMod 7, s≠0 ∨ t≠0 →
    q 5 1 4 3 6 s t≠0 ∨ q 3 1 1 5 4 s t≠0 := by decide +kernel

theorem class2 : ∀ s t : ZMod 3, s≠0 ∨ t≠0 →
    q 1 1 2 2 1 s t≠0 := by decide +kernel

theorem class3 : ∀ s t w : ZMod 4,
    (s=1 ∨ s=3 ∨ t=1 ∨ t=3) →
    q 1 0 0 0 1 s t=w^2 → (0:ZMod 4)≠2*q 1 0 0 0 1 s t := by decide +kernel

theorem char11 :
    (¬∃ x : ZMod 11, x*x=7) ∧ (∃ x : ZMod 11, x*x=1) ∧
    (¬∃ x : ZMod 11, x*x=8) := by decide +kernel

theorem char19 :
    (∃ x : ZMod 19, x*x=7) ∧ (¬∃ x : ZMod 19, x*x=8) := by decide +kernel

end W9061577.Minus259
