import Mathlib

/-! Research-only arithmetic interfaces for the private parallel-pole decoder. -/
namespace Fleet661ParallelPoles

theorem closePair_norm_switch (x : ℤ) :
    (-(x+2)+(x+1))^2 + (-1+(1-x))^2 = x^2 + 1 := by ring

theorem closePair_diag_one (x : ℤ) :
    (2*x+1)^2+(x+2)^2 = 5*x^2+8*x+5 := by ring

theorem closePair_diag_two (x : ℤ) :
    (2*x+3)^2+(2-x)^2 = 5*x^2+8*x+13 := by ring

theorem closePair_diag_three (x : ℤ) :
    (2*x+1)^2+(x+4)^2 = 5*x^2+12*x+17 := by ring

theorem closePair_diag_four (x : ℤ) :
    (2*x+3)^2+x^2 = 5*x^2+12*x+9 := by ring

theorem closePair_resultant (x : ℤ) :
    32 = 16*(x^2+1) - (((x+2)^2+1)-(x^2+1))*(4*x-4) := by ring

theorem triangleDifference_norm13_impossible (a b c d : ℤ)
    (ha : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2)
    (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hc : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2)
    (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (hab : a = -2 ∨ a = 2 → b = 0)
    (hcd : c = -2 ∨ c = 2 → d = 0) :
    (a-c)^2+(b-d)^2 ≠ 13 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;>
    norm_num at *

theorem pairedEnergy_growth_certificate : (27 : ℚ)/15 = 9/5 := by norm_num

end Fleet661ParallelPoles
