import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive887441 : Nat.Prime 887441 ∧ FourNonempty 887441 := by
  refine ⟨p887441,?_⟩
  intro k
  fin_cases k
  · exact ⟨787551407089,positive 26 2 p787551407089 (by decide +kernel)⟩
  · exact ⟨787551524299,positive 19 3 p787551524299 (by decide +kernel)⟩
  · exact ⟨787536598139,positive 36 2 p787536598139 (by decide +kernel)⟩
  · exact ⟨787551527897,positive 15 2 p787551527897 (by decide +kernel)⟩

#print axioms positive887441

end A154258.FourSetSeparation.Inventory
