import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive488417 : Nat.Prime 488417 ∧ FourNonempty 488417 := by
  refine ⟨p488417,?_⟩
  intro k
  fin_cases k
  · exact ⟨238551165877,positive 7 2 p238551165877 (by decide +kernel)⟩
  · exact ⟨238551165799,positive 11 3 p238551165799 (by decide +kernel)⟩
  · exact ⟨238551044503,positive 26 3 p238551044503 (by decide +kernel)⟩
  · exact ⟨238550969497,positive 27 2 p238550969497 (by decide +kernel)⟩

#print axioms positive488417

end A154258.FourSetSeparation.Inventory
