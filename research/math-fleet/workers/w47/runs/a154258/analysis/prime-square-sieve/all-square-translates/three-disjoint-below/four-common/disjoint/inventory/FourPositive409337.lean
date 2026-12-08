import FourSetWitness
import FourProofP012
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive409337 : Nat.Prime 409337 ∧ FourNonempty 409337 := by
  refine ⟨p409337,?_⟩
  intro k
  fin_cases k
  · exact ⟨167556779557,positive 7 2 p167556779557 (by decide +kernel)⟩
  · exact ⟨167556775387,positive 19 3 p167556775387 (by decide +kernel)⟩
  · exact ⟨167541849227,positive 36 2 p167541849227 (by decide +kernel)⟩
  · exact ⟨167556779591,positive 2 3 p167556779591 (by decide +kernel)⟩

#print axioms positive409337

end A154258.FourSetSeparation.Inventory
