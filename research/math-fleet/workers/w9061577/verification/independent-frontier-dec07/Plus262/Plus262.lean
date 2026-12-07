import Mathlib

namespace W9061577.Plus262

def q {R : Type*} [CommRing R] (a b c d e s t : R) : R :=
  a*t^4 + b*s*t^3 + c*s^2*t^2 + d*s^3*t + e*s^4

theorem class2 : ∀ s t : ZMod 3, (s ≠ 0 ∨ t ≠ 0) →
    q 1 0 2 0 1 s t ≠ 0 := by decide +kernel

def class3Test (s t : ZMod 32) : Prop :=
  let f := q 9 20 22 4 29 s t
  let g := q 0 0 16 0 16 s t
  g ≠ 4*f ∧ g ≠ 12*f ∧ g ≠ 20*f ∧ g ≠ 28*f

theorem class3 : ∀ u : ZMod 32, class3Test u 1 ∧ class3Test 1 (2*u) := by
  unfold class3Test
  decide +kernel

theorem char11 : (∃ x : ZMod 11, x*x = 3) ∧
    (¬∃ x : ZMod 11, x*x = 6) ∧ (¬∃ x : ZMod 11, x*x = 2) := by decide +kernel

theorem char17 : (¬∃ x : ZMod 17, x*x = 6) ∧ (∃ x : ZMod 17, x*x = 2) := by decide +kernel

end W9061577.Plus262
