import FourSetWitness
import FourProofP009
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive69929 : Nat.Prime 69929 ∧ FourNonempty 69929 := by
  refine ⟨p69929,?_⟩
  intro k
  fin_cases k
  · exact ⟨4889943649,positive 26 2 p4889943649 (by decide +kernel)⟩
  · exact ⟨4890064951,positive 11 3 p4890064951 (by decide +kernel)⟩
  · exact ⟨4889747237,positive 28 3 p4889747237 (by decide +kernel)⟩
  · exact ⟨4890064457,positive 15 2 p4890064457 (by decide +kernel)⟩

#print axioms positive69929

end A154258.FourSetSeparation.Inventory
