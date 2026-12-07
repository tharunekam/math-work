import Mathlib

namespace W9061577.Pair263

def aff {R : Type*} [CommRing R] (a b c d e u : R) : R :=
  (((e*u+d)*u+c)*u+b)*u+a

theorem minus_root : ∀ u : ZMod 263,
    aff 150 98 216 13 198 u = 0 ↔ u = 171 := by decide +kernel

theorem plus_root : ∀ u : ZMod 263,
    aff 242 189 184 250 221 u = 0 ↔ u = 205 := by decide +kernel

theorem nonsquares : (¬∃ v : ZMod 263, v*v=113) ∧
    (¬∃ v : ZMod 263, v*v=247) := by decide +kernel

theorem minus_other : ∀ u : ZMod 263,
    aff 191 174 110 151 227 u ≠ 0 ∨
    aff 122 193 151 89 129 u ≠ 0 := by decide +kernel

end W9061577.Pair263
