import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive589297 : Nat.Prime 589297 ∧ FourNonempty 589297 := by
  refine ⟨p589297,?_⟩
  intro k
  fin_cases k
  · exact ⟨347270954189,positive 8 2 p347270954189 (by decide +kernel)⟩
  · exact ⟨347270950027,positive 19 3 p347270950027 (by decide +kernel)⟩
  · exact ⟨347003039923,positive 42 2 p347003039923 (by decide +kernel)⟩
  · exact ⟨347270954227,positive 6 2 p347270954227 (by decide +kernel)⟩

#print axioms positive589297

end A154258.FourSetSeparation.Inventory
