import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive958963 : Nat.Prime 958963 ∧ FourNonempty 958963 := by
  refine ⟨p958963,?_⟩
  intro k
  fin_cases k
  · exact ⟨919610006713,positive 23 2 p919610006713 (by decide +kernel)⟩
  · exact ⟨919609521139,positive 29 3 p919609521139 (by decide +kernel)⟩
  · exact ⟨919610035373,positive 4 3 p919610035373 (by decide +kernel)⟩
  · exact ⟨919609838977,positive 27 2 p919609838977 (by decide +kernel)⟩

#print axioms positive958963

end A154258.FourSetSeparation.Inventory
