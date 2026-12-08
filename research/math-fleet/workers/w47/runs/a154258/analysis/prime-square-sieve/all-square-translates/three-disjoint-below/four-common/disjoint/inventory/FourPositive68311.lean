import FourSetWitness
import FourProofP009
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive68311 : Nat.Prime 68311 ∧ FourNonempty 68311 := by
  refine ⟨p68311,?_⟩
  intro k
  fin_cases k
  · exact ⟨4666385957,positive 20 2 p4666385957 (by decide +kernel)⟩
  · exact ⟨4666392487,positive 13 3 p4666392487 (by decide +kernel)⟩
  · exact ⟨4666392587,positive 12 2 p4666392587 (by decide +kernel)⟩
  · exact ⟨4662868169,positive 33 2 p4662868169 (by decide +kernel)⟩

#print axioms positive68311

end A154258.FourSetSeparation.Inventory
