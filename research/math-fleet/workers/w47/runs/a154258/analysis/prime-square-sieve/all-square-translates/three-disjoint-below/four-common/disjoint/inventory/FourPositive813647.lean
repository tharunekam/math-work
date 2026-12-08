import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive813647 : Nat.Prime 813647 ∧ FourNonempty 813647 := by
  refine ⟨p813647,?_⟩
  intro k
  fin_cases k
  · exact ⟨662021440589,positive 8 2 p662021440589 (by decide +kernel)⟩
  · exact ⟨662021440231,positive 14 3 p662021440231 (by decide +kernel)⟩
  · exact ⟨662021440009,positive 15 2 p662021440009 (by decide +kernel)⟩
  · exact ⟨662021438051,positive 18 2 p662021438051 (by decide +kernel)⟩

#print axioms positive813647

end A154258.FourSetSeparation.Inventory
