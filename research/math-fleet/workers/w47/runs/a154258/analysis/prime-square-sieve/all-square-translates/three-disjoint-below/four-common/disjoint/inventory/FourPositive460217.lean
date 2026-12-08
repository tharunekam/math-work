import FourSetWitness
import FourProofP012
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive460217 : Nat.Prime 460217 ∧ FourNonempty 460217 := by
  refine ⟨p460217,?_⟩
  intro k
  fin_cases k
  · exact ⟨211634106941,positive 41 4 p211634106941 (by decide +kernel)⟩
  · exact ⟨211799682907,positive 19 3 p211799682907 (by decide +kernel)⟩
  · exact ⟨211799686489,positive 15 2 p211799686489 (by decide +kernel)⟩
  · exact ⟨211799676169,positive 21 2 p211799676169 (by decide +kernel)⟩

#print axioms positive460217

end A154258.FourSetSeparation.Inventory
