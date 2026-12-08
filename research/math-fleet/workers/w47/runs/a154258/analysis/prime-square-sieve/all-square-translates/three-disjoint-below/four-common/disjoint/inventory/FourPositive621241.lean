import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive621241 : Nat.Prime 621241 ∧ FourNonempty 621241 := by
  refine ⟨p621241,?_⟩
  intro k
  fin_cases k
  · exact ⟨385940380069,positive 7 2 p385940380069 (by decide +kernel)⟩
  · exact ⟨385940258687,positive 26 3 p385940258687 (by decide +kernel)⟩
  · exact ⟨385925449739,positive 36 2 p385925449739 (by decide +kernel)⟩
  · exact ⟨385940379871,positive 13 3 p385940379871 (by decide +kernel)⟩

#print axioms positive621241

end A154258.FourSetSeparation.Inventory
