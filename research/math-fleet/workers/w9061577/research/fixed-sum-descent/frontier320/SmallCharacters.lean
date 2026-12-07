import Mathlib

namespace W9061577.SmallCharacters

set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev A := ZMod 13
abbrev B := ZMod 11
abbrev C := ZMod 89

local instance : Fact (Nat.Prime 89) := ⟨by decide⟩

def f13 (s t : A) : A := 10*s^4+2*s^3*t+10*s^2*t^2+12*s*t^3+9*t^4
def χ13 (x y : A) : A := (x*y)^6

theorem case13 : ∀ s t : A, f13 s t=1 → χ13 (3*s-4*t) (3*s-7*t) ≠ 1 := by decide
theorem units13 : χ13 (-1) (-1)=1 ∧ χ13 8 7=1 ∧ χ13 2 5=1 ∧ χ13 12 10=1 := by decide
theorem control13 : f13 0 2=1 ∧ χ13 (-8) (-14)=12 := by decide

def f11 (s t : B) : B := 2*s^4+5*s^3*t+7*s^2*t^2+5*s*t^3+t^4
def χ11 (x y : B) : B := x^5*y

theorem case11 : ∀ s t : B, f11 s t=1 → χ11 (9*s-2*t) (9*s-4*t) ≠ 1 := by decide
theorem units11 : χ11 (-1) (-1)=1 ∧ χ11 10 10=1 ∧ χ11 2 10=1 ∧ χ11 10 10=1 := by decide
theorem control11 : f11 0 1=1 ∧ χ11 (-2) (-4)=7 := by decide

def f89 (s t : C) : C := 82*s^4+39*s^3*t+23*s^2*t^2+74*s*t^3+3*t^4
def χ89 (x y : C) : C × C := (x^44,(y/x)^11)

theorem case89 : ∀ s t : C, f89 s t=1 → χ89 (7*s-26*t) (7*s-76*t) ≠ (88,55) := by decide
theorem units89 :
    χ89 (-1) (-1)=(1,1) ∧ χ89 73 22=(1,1) ∧ χ89 40 53=(1,1) ∧ χ89 7 35=(88,55) := by decide
theorem control89 : f89 (-5) (-4)=1 ∧ χ89 69 269=(1,55) := by decide

end W9061577.SmallCharacters
