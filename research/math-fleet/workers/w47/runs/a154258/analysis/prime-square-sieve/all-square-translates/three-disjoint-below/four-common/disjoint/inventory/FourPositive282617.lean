import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive282617 : Nat.Prime 282617 ∧ FourNonempty 282617 := by
  refine ⟨p282617,?_⟩
  intro k
  fin_cases k
  · exact ⟨79872340033,positive 23 2 p79872340033 (by decide +kernel)⟩
  · exact ⟨79872368599,positive 11 3 p79872368599 (by decide +kernel)⟩
  · exact ⟨75064841723,positive 48 2 p75064841723 (by decide +kernel)⟩
  · exact ⟨59507357641,positive 51 2 p59507357641 (by decide +kernel)⟩

#print axioms positive282617

end A154258.FourSetSeparation.Inventory
