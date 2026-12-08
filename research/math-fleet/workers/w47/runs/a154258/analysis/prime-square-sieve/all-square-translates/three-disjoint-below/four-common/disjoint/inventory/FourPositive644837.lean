import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive644837 : Nat.Prime 644837 ∧ FourNonempty 644837 := by
  refine ⟨p644837,?_⟩
  intro k
  fin_cases k
  · exact ⟨415814755583,positive 16 2 p415814755583 (by decide +kernel)⟩
  · exact ⟨411007229587,positive 48 4 p411007229587 (by decide +kernel)⟩
  · exact ⟨415799826227,positive 36 2 p415799826227 (by decide +kernel)⟩
  · exact ⟨415814756587,positive 6 2 p415814756587 (by decide +kernel)⟩

#print axioms positive644837

end A154258.FourSetSeparation.Inventory
