import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive649529 : Nat.Prime 649529 ∧ FourNonempty 649529 := by
  refine ⟨p649529,?_⟩
  intro k
  fin_cases k
  · exact ⟨421887921821,positive 8 2 p421887921821 (by decide +kernel)⟩
  · exact ⟨421887920243,positive 17 3 p421887920243 (by decide +kernel)⟩
  · exact ⟨421887919267,positive 18 2 p421887919267 (by decide +kernel)⟩
  · exact ⟨421887919283,positive 18 2 p421887919283 (by decide +kernel)⟩

#print axioms positive649529

end A154258.FourSetSeparation.Inventory
