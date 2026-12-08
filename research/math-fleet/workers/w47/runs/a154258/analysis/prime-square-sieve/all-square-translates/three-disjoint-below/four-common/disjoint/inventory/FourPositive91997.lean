import FourSetWitness
import FourProofP009
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive91997 : Nat.Prime 91997 ∧ FourNonempty 91997 := by
  refine ⟨p91997,?_⟩
  intro k
  fin_cases k
  · exact ⟨8463447997,positive 7 2 p8463447997 (by decide +kernel)⟩
  · exact ⟨8463447631,positive 14 3 p8463447631 (by decide +kernel)⟩
  · exact ⟨8463401651,positive 24 2 p8463401651 (by decide +kernel)⟩
  · exact ⟨8463448033,positive 3 2 p8463448033 (by decide +kernel)⟩

#print axioms positive91997

end A154258.FourSetSeparation.Inventory
