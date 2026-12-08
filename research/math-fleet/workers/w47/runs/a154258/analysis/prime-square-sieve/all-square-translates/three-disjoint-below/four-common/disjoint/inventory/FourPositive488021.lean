import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive488021 : Nat.Prime 488021 ∧ FourNonempty 488021 := by
  refine ⟨p488021,?_⟩
  intro k
  fin_cases k
  · exact ⟨238164375049,positive 26 2 p238164375049 (by decide +kernel)⟩
  · exact ⟨238164496351,positive 11 3 p238164496351 (by decide +kernel)⟩
  · exact ⟨238164495841,positive 15 2 p238164495841 (by decide +kernel)⟩
  · exact ⟨238164485521,positive 21 2 p238164485521 (by decide +kernel)⟩

#print axioms positive488021

end A154258.FourSetSeparation.Inventory
