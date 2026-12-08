import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive515923 : Nat.Prime 515923 ∧ FourNonempty 515923 := by
  refine ⟨p515923,?_⟩
  intro k
  fin_cases k
  · exact ⟨266176420537,positive 26 2 p266176420537 (by decide +kernel)⟩
  · exact ⟨266176541551,positive 14 3 p266176541551 (by decide +kernel)⟩
  · exact ⟨266176541933,positive 4 3 p266176541933 (by decide +kernel)⟩
  · exact ⟨266176541951,positive 2 3 p266176541951 (by decide +kernel)⟩

#print axioms positive515923

end A154258.FourSetSeparation.Inventory
