import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive304663 : Nat.Prime 304663 ∧ FourNonempty 304663 := by
  refine ⟨p304663,?_⟩
  intro k
  fin_cases k
  · exact ⟨92118134837,positive 44 2 p92118134837 (by decide +kernel)⟩
  · exact ⟨92819543191,positive 14 3 p92819543191 (by decide +kernel)⟩
  · exact ⟨92819543573,positive 4 3 p92819543573 (by decide +kernel)⟩
  · exact ⟨92818197323,positive 31 3 p92818197323 (by decide +kernel)⟩

#print axioms positive304663

end A154258.FourSetSeparation.Inventory
