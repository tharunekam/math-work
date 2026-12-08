import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive316853 : Nat.Prime 316853 ∧ FourNonempty 316853 := by
  refine ⟨p316853,?_⟩
  intro k
  fin_cases k
  · exact ⟨100395823589,positive 8 2 p100395823589 (by decide +kernel)⟩
  · exact ⟨100395823519,positive 11 3 p100395823519 (by decide +kernel)⟩
  · exact ⟨100332577633,positive 39 2 p100332577633 (by decide +kernel)⟩
  · exact ⟨100395627217,positive 27 2 p100395627217 (by decide +kernel)⟩

#print axioms positive316853

end A154258.FourSetSeparation.Inventory
