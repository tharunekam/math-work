import FourSetWitness
import FourProofP004
import FourProofP019

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive6473 : Nat.Prime 6473 ∧ FourNonempty 6473 := by
  refine ⟨p6473,?_⟩
  intro k
  fin_cases k
  · exact ⟨41899717,positive 7 2 p41899717 (by decide +kernel)⟩
  · exact ⟨41824703,positive 25 3 p41824703 (by decide +kernel)⟩
  · exact ⟨41898749,positive 16 3 p41898749 (by decide +kernel)⟩
  · exact ⟨38375177,positive 33 2 p38375177 (by decide +kernel)⟩

#print axioms positive6473

end A154258.FourSetSeparation.Inventory
