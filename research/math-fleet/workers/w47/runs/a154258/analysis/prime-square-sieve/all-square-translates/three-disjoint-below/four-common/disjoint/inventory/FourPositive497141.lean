import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive497141 : Nat.Prime 497141 ∧ FourNonempty 497141 := by
  refine ⟨p497141,?_⟩
  intro k
  fin_cases k
  · exact ⟨247149052489,positive 26 2 p247149052489 (by decide +kernel)⟩
  · exact ⟨247149173647,positive 13 3 p247149173647 (by decide +kernel)⟩
  · exact ⟨247149171307,positive 18 2 p247149171307 (by decide +kernel)⟩
  · exact ⟨247149162961,positive 21 2 p247149162961 (by decide +kernel)⟩

#print axioms positive497141

end A154258.FourSetSeparation.Inventory
