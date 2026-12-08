import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive940073 : Nat.Prime 940073 ∧ FourNonempty 940073 := by
  refine ⟨p940073,?_⟩
  intro k
  fin_cases k
  · exact ⟨883737245317,positive 7 2 p883737245317 (by decide +kernel)⟩
  · exact ⟨883736731099,positive 29 3 p883736731099 (by decide +kernel)⟩
  · exact ⟨883737198947,positive 24 5 p883737198947 (by decide +kernel)⟩
  · exact ⟨878929718371,positive 48 4 p878929718371 (by decide +kernel)⟩

#print axioms positive940073

end A154258.FourSetSeparation.Inventory
