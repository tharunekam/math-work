import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive923617 : Nat.Prime 923617 ∧ FourNonempty 923617 := by
  refine ⟨p923617,?_⟩
  intro k
  fin_cases k
  · exact ⟨853068241297,positive 26 2 p853068241297 (by decide +kernel)⟩
  · exact ⟨853068358507,positive 19 3 p853068358507 (by decide +kernel)⟩
  · exact ⟨853064838121,positive 33 2 p853064838121 (by decide +kernel)⟩
  · exact ⟨853068345001,positive 22 3 p853068345001 (by decide +kernel)⟩

#print axioms positive923617

end A154258.FourSetSeparation.Inventory
