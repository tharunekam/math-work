import FourSetWitness
import FourProofP009
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive82763 : Nat.Prime 82763 ∧ FourNonempty 82763 := by
  refine ⟨p82763,?_⟩
  intro k
  fin_cases k
  · exact ⟨6849713183,positive 16 2 p6849713183 (by decide +kernel)⟩
  · exact ⟨6849713791,positive 14 3 p6849713791 (by decide +kernel)⟩
  · exact ⟨6846189601,positive 33 2 p6846189601 (by decide +kernel)⟩
  · exact ⟨6849714043,positive 12 4 p6849714043 (by decide +kernel)⟩

#print axioms positive82763

end A154258.FourSetSeparation.Inventory
