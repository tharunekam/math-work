import FourSetWitness
import FourProofP013
import FourProofP024
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive665131 : Nat.Prime 665131 ∧ FourNonempty 665131 := by
  refine ⟨p665131,?_⟩
  intro k
  fin_cases k
  · exact ⟨442399247149,positive 7 2 p442399247149 (by decide +kernel)⟩
  · exact ⟨440562935257,positive 46 3 p440562935257 (by decide +kernel)⟩
  · exact ⟨442399240403,positive 20 3 p442399240403 (by decide +kernel)⟩
  · exact ⟨442399243003,positive 19 3 p442399243003 (by decide +kernel)⟩

#print axioms positive665131

end A154258.FourSetSeparation.Inventory
