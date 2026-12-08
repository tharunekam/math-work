import FourSetWitness
import FourProofP009
import FourProofP020

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive63743 : Nat.Prime 63743 ∧ FourNonempty 63743 := by
  refine ⟨p63743,?_⟩
  intro k
  fin_cases k
  · exact ⟨4063169063,positive 16 2 p4063169063 (by decide +kernel)⟩
  · exact ⟨4063169959,positive 11 3 p4063169959 (by decide +kernel)⟩
  · exact ⟨4063169449,positive 15 2 p4063169449 (by decide +kernel)⟩
  · exact ⟨4063167491,positive 18 2 p4063167491 (by decide +kernel)⟩

#print axioms positive63743

end A154258.FourSetSeparation.Inventory
