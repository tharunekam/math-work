import FourSetWitness
import FourProofP003
import FourProofP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive3257 : Nat.Prime 3257 ∧ FourNonempty 3257 := by
  refine ⟨p3257,?_⟩
  intro k
  fin_cases k
  · exact ⟨10608029,positive 8 2 p10608029 (by decide +kernel)⟩
  · exact ⟨10607671,positive 14 3 p10607671 (by decide +kernel)⟩
  · exact ⟨10607449,positive 15 2 p10607449 (by decide +kernel)⟩
  · exact ⟨10597129,positive 21 2 p10597129 (by decide +kernel)⟩

#print axioms positive3257

end A154258.FourSetSeparation.Inventory
