import FourSetWitness
import FourProofP009
import FourProofP020

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive62189 : Nat.Prime 62189 ∧ FourNonempty 62189 := by
  refine ⟨p62189,?_⟩
  intro k
  fin_cases k
  · exact ⟨3867464957,positive 20 2 p3867464957 (by decide +kernel)⟩
  · exact ⟨3867471631,positive 11 3 p3867471631 (by decide +kernel)⟩
  · exact ⟨3867471121,positive 15 2 p3867471121 (by decide +kernel)⟩
  · exact ⟨3867275329,positive 27 2 p3867275329 (by decide +kernel)⟩

#print axioms positive62189

end A154258.FourSetSeparation.Inventory
