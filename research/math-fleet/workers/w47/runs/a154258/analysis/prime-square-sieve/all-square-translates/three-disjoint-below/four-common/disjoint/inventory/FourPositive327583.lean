import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive327583 : Nat.Prime 327583 ∧ FourNonempty 327583 := by
  refine ⟨p327583,?_⟩
  intro k
  fin_cases k
  · exact ⟨107310621877,positive 7 2 p107310621877 (by decide +kernel)⟩
  · exact ⟨107301394423,positive 35 3 p107301394423 (by decide +kernel)⟩
  · exact ⟨107310621289,positive 15 2 p107310621289 (by decide +kernel)⟩
  · exact ⟨107310610969,positive 21 2 p107310610969 (by decide +kernel)⟩

#print axioms positive327583

end A154258.FourSetSeparation.Inventory
