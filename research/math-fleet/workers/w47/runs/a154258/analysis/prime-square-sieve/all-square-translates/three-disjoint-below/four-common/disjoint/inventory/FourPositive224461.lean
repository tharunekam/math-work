import FourSetWitness
import FourProofP011
import FourProofP022
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive224461 : Nat.Prime 224461 ∧ FourNonempty 224461 := by
  refine ⟨p224461,?_⟩
  intro k
  fin_cases k
  · exact ⟨50380562213,positive 32 2 p50380562213 (by decide +kernel)⟩
  · exact ⟨48546428617,positive 46 3 p48546428617 (by decide +kernel)⟩
  · exact ⟨17431460429,positive 52 3 p17431460429 (by decide +kernel)⟩
  · exact ⟨50382740539,positive 6 2 p50382740539 (by decide +kernel)⟩

#print axioms positive224461

end A154258.FourSetSeparation.Inventory
