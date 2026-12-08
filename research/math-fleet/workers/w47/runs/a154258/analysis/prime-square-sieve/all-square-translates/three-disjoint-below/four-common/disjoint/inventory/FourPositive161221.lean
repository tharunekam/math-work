import FourSetWitness
import FourProofP010
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive161221 : Nat.Prime 161221 ∧ FourNonempty 161221 := by
  refine ⟨p161221,?_⟩
  intro k
  fin_cases k
  · exact ⟨25290802109,positive 44 2 p25290802109 (by decide +kernel)⟩
  · exact ⟨25991378779,positive 30 5 p25991378779 (by decide +kernel)⟩
  · exact ⟨25992208267,positive 18 2 p25992208267 (by decide +kernel)⟩
  · exact ⟨25992199921,positive 21 2 p25992199921 (by decide +kernel)⟩

#print axioms positive161221

end A154258.FourSetSeparation.Inventory
