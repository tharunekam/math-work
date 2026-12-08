import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive688969 : Nat.Prime 688969 ∧ FourNonempty 688969 := by
  refine ⟨p688969,?_⟩
  intro k
  fin_cases k
  · exact ⟨474678282941,positive 8 2 p474678282941 (by decide +kernel)⟩
  · exact ⟨472841971057,positive 46 3 p472841971057 (by decide +kernel)⟩
  · exact ⟨474678280387,positive 18 2 p474678280387 (by decide +kernel)⟩
  · exact ⟨474678282979,positive 6 2 p474678282979 (by decide +kernel)⟩

#print axioms positive688969

end A154258.FourSetSeparation.Inventory
