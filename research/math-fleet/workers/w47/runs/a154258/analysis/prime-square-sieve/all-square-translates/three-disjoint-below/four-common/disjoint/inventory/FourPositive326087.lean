import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive326087 : Nat.Prime 326087 ∧ FourNonempty 326087 := by
  refine ⟨p326087,?_⟩
  intro k
  fin_cases k
  · exact ⟨106332731473,positive 11 4 p106332731473 (by decide +kernel)⟩
  · exact ⟨106332727387,positive 19 3 p106332727387 (by decide +kernel)⟩
  · exact ⟨106332731573,positive 4 3 p106332731573 (by decide +kernel)⟩
  · exact ⟨106332731579,positive 7 3 p106332731579 (by decide +kernel)⟩

#print axioms positive326087

end A154258.FourSetSeparation.Inventory
