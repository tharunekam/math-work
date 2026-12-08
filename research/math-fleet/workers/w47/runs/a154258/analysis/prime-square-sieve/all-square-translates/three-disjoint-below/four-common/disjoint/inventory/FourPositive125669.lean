import FourSetWitness
import FourProofP010
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive125669 : Nat.Prime 125669 ∧ FourNonempty 125669 := by
  refine ⟨p125669,?_⟩
  intro k
  fin_cases k
  · exact ⟨15792697549,positive 7 2 p15792697549 (by decide +kernel)⟩
  · exact ⟨15792576167,positive 26 3 p15792576167 (by decide +kernel)⟩
  · exact ⟨15792622543,positive 25 3 p15792622543 (by decide +kernel)⟩
  · exact ⟨15792686641,positive 21 2 p15792686641 (by decide +kernel)⟩

#print axioms positive125669

end A154258.FourSetSeparation.Inventory
