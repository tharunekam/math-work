import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive756773 : Nat.Prime 756773 ∧ FourNonempty 756773 := by
  refine ⟨p756773,?_⟩
  intro k
  fin_cases k
  · exact ⟨572705373517,positive 7 2 p572705373517 (by decide +kernel)⟩
  · exact ⟨572705362577,positive 21 4 p572705362577 (by decide +kernel)⟩
  · exact ⟨564926631487,positive 49 3 p564926631487 (by decide +kernel)⟩
  · exact ⟨572701848977,positive 33 2 p572701848977 (by decide +kernel)⟩

#print axioms positive756773

end A154258.FourSetSeparation.Inventory
