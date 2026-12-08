import FourSetWitness
import FourProofP010
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive171253 : Nat.Prime 171253 ∧ FourNonempty 171253 := by
  refine ⟨p171253,?_⟩
  intro k
  fin_cases k
  · exact ⟨29327468617,positive 26 2 p29327468617 (by decide +kernel)⟩
  · exact ⟨29264344001,positive 39 5 p29264344001 (by decide +kernel)⟩
  · exact ⟨29264344033,positive 39 2 p29264344033 (by decide +kernel)⟩
  · exact ⟨29327585851,positive 19 3 p29327585851 (by decide +kernel)⟩

#print axioms positive171253

end A154258.FourSetSeparation.Inventory
