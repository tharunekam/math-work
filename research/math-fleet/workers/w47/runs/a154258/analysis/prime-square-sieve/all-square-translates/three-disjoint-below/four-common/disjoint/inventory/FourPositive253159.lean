import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive253159 : Nat.Prime 253159 ∧ FourNonempty 253159 := by
  refine ⟨p253159,?_⟩
  intro k
  fin_cases k
  · exact ⟨64087300973,positive 32 2 p64087300973 (by decide +kernel)⟩
  · exact ⟨64089357887,positive 26 3 p64089357887 (by decide +kernel)⟩
  · exact ⟨64089478681,positive 15 2 p64089478681 (by decide +kernel)⟩
  · exact ⟨64089468361,positive 21 2 p64089468361 (by decide +kernel)⟩

#print axioms positive253159

end A154258.FourSetSeparation.Inventory
