import FourSetWitness
import FourProofP009
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive65609 : Nat.Prime 65609 ∧ FourNonempty 65609 := by
  refine ⟨p65609,?_⟩
  intro k
  fin_cases k
  · exact ⟨4138960733,positive 41 4 p4138960733 (by decide +kernel)⟩
  · exact ⟨4304540791,positive 11 3 p4304540791 (by decide +kernel)⟩
  · exact ⟨4304540281,positive 15 2 p4304540281 (by decide +kernel)⟩
  · exact ⟨4304540297,positive 15 2 p4304540297 (by decide +kernel)⟩

#print axioms positive65609

end A154258.FourSetSeparation.Inventory
