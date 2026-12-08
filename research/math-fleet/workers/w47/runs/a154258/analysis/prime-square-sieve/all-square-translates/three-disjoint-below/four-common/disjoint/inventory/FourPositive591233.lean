import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive591233 : Nat.Prime 591233 ∧ FourNonempty 591233 := by
  refine ⟨p591233,?_⟩
  intro k
  fin_cases k
  · exact ⟨349556460277,positive 7 2 p349556460277 (by decide +kernel)⟩
  · exact ⟨349556460199,positive 11 3 p349556460199 (by decide +kernel)⟩
  · exact ⟨349556413931,positive 24 2 p349556413931 (by decide +kernel)⟩
  · exact ⟨349556460313,positive 3 2 p349556460313 (by decide +kernel)⟩

#print axioms positive591233

end A154258.FourSetSeparation.Inventory
