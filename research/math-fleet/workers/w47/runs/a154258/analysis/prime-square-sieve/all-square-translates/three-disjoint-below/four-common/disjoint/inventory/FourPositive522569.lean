import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive522569 : Nat.Prime 522569 ∧ FourNonempty 522569 := by
  refine ⟨p522569,?_⟩
  intro k
  fin_cases k
  · exact ⟨240127079663,positive 52 2 p240127079663 (by decide +kernel)⟩
  · exact ⟨272644865323,positive 43 3 p272644865323 (by decide +kernel)⟩
  · exact ⟨273078359627,positive 12 2 p273078359627 (by decide +kernel)⟩
  · exact ⟨273078358187,positive 17 3 p273078358187 (by decide +kernel)⟩

#print axioms positive522569

end A154258.FourSetSeparation.Inventory
