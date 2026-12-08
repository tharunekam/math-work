import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive663161 : Nat.Prime 663161 ∧ FourNonempty 663161 := by
  refine ⟨p663161,?_⟩
  intro k
  fin_cases k
  · exact ⟨439782511901,positive 8 2 p439782511901 (by decide +kernel)⟩
  · exact ⟨439781165651,positive 31 3 p439781165651 (by decide +kernel)⟩
  · exact ⟨439767581579,positive 36 2 p439767581579 (by decide +kernel)⟩
  · exact ⟨439782509363,positive 18 2 p439782509363 (by decide +kernel)⟩

#print axioms positive663161

end A154258.FourSetSeparation.Inventory
