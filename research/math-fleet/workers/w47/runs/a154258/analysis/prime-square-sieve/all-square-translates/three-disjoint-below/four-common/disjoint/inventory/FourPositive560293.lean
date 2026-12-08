import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive560293 : Nat.Prime 560293 ∧ FourNonempty 560293 := by
  refine ⟨p560293,?_⟩
  intro k
  fin_cases k
  · exact ⟨313928244863,positive 16 2 p313928244863 (by decide +kernel)⟩
  · exact ⟨313928245759,positive 11 3 p313928245759 (by decide +kernel)⟩
  · exact ⟨313864999873,positive 39 2 p313864999873 (by decide +kernel)⟩
  · exact ⟨313928245867,positive 6 2 p313928245867 (by decide +kernel)⟩

#print axioms positive560293

end A154258.FourSetSeparation.Inventory
