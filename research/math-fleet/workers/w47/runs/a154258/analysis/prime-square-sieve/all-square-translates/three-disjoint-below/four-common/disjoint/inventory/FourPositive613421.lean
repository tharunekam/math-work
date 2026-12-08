import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive613421 : Nat.Prime 613421 ∧ FourNonempty 613421 := by
  refine ⟨p613421,?_⟩
  intro k
  fin_cases k
  · exact ⟨376283976973,positive 31 2 p376283976973 (by decide +kernel)⟩
  · exact ⟨376285126817,positive 27 4 p376285126817 (by decide +kernel)⟩
  · exact ⟨376285322641,positive 15 2 p376285322641 (by decide +kernel)⟩
  · exact ⟨376284491227,positive 30 2 p376284491227 (by decide +kernel)⟩

#print axioms positive613421

end A154258.FourSetSeparation.Inventory
