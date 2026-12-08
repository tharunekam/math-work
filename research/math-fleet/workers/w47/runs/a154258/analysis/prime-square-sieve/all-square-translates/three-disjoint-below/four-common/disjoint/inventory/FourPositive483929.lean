import FourSetWitness
import FourProofP012
import FourProofP023
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive483929 : Nat.Prime 483929 ∧ FourNonempty 483929 := by
  refine ⟨p483929,?_⟩
  intro k
  fin_cases k
  · exact ⟨234185098733,positive 32 2 p234185098733 (by decide +kernel)⟩
  · exact ⟨234186762811,positive 29 3 p234186762811 (by decide +kernel)⟩
  · exact ⟨234187276993,positive 10 3 p234187276993 (by decide +kernel)⟩
  · exact ⟨234183752489,positive 33 2 p234183752489 (by decide +kernel)⟩

#print axioms positive483929

end A154258.FourSetSeparation.Inventory
