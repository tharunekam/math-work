import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive758363 : Nat.Prime 758363 ∧ FourNonempty 758363 := by
  refine ⟨p758363,?_⟩
  intro k
  fin_cases k
  · exact ⟨521798148589,positive 53 4 p521798148589 (by decide +kernel)⟩
  · exact ⟨575090281951,positive 37 3 p575090281951 (by decide +kernel)⟩
  · exact ⟨575114439773,positive 4 3 p575114439773 (by decide +kernel)⟩
  · exact ⟨575114439791,positive 2 3 p575114439791 (by decide +kernel)⟩

#print axioms positive758363

end A154258.FourSetSeparation.Inventory
