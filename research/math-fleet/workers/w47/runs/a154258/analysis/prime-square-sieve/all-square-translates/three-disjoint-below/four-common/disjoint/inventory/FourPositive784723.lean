import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive784723 : Nat.Prime 784723 ∧ FourNonempty 784723 := by
  refine ⟨p784723,?_⟩
  intro k
  fin_cases k
  · exact ⟨615790065337,positive 26 2 p615790065337 (by decide +kernel)⟩
  · exact ⟨615784483841,positive 34 3 p615784483841 (by decide +kernel)⟩
  · exact ⟨615790186733,positive 4 3 p615790186733 (by decide +kernel)⟩
  · exact ⟨615790184171,positive 18 2 p615790184171 (by decide +kernel)⟩

#print axioms positive784723

end A154258.FourSetSeparation.Inventory
