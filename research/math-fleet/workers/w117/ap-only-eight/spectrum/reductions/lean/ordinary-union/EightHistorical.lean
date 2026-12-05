import W117StrengthenedEightRed

namespace W117EightHistorical

def reds167 : List Nat := [261, 248, 229, 170, 203, 254, 110, 77, 122]

theorem original167 (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ reds167, f x = true) : False := by
  apply W117ExactGuardEightRed.red_excluded f hf
  intro x hx
  apply hr x
  simp [W117ExactGuardEightRed.reds] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def reds173 : List Nat := [261, 248, 229, 170, 203, 254, 110, 122]

theorem original173 (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ reds173, f x = true) : False := by
  apply W117ExactGuardEightRed.red_excluded f hf
  intro x hx
  apply hr x
  simp [W117ExactGuardEightRed.reds] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end W117EightHistorical

#print axioms W117EightHistorical.original167
#print axioms W117EightHistorical.original173
