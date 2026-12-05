import Mathlib
import FormalConjectures.ErdosProblems.«30»

/-! A fourteen-mark Sidon witness obtained from independent Bose charts. -/

namespace W65.IndependentRuler

/-- The independent four-chart witness, shifted one unit into the upstream interval. -/
def marks : Finset Nat := {1, 10, 29, 33, 41, 47, 54, 71, 74, 76, 110, 125, 126, 136}

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem marks_sidon : IsSidon (marks : Set Nat) := by
  change ∀ a ∈ marks, ∀ b ∈ marks, ∀ c ∈ marks, ∀ d ∈ marks,
    a+c=b+d → (a=b ∧ c=d) ∨ (a=d ∧ c=b)
  decide

theorem fourteen_le_h136 : 14 ≤ Erdos30.h 136 := by
  have hc : marks.card = 14 := by decide
  rw [← hc]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by decide), marks_sidon⟩

#print axioms marks_sidon
#print axioms fourteen_le_h136

end W65.IndependentRuler
