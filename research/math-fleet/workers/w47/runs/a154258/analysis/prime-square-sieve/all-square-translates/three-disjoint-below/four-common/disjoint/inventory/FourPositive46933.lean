import FourSetWitness
import FourProofP008
import FourProofP020

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive46933 : Nat.Prime 46933 ∧ FourNonempty 46933 := by
  refine ⟨p46933,?_⟩
  intro k
  fin_cases k
  · exact ⟨2202705503,positive 16 2 p2202705503 (by decide +kernel)⟩
  · exact ⟨2202677831,positive 23 3 p2202677831 (by decide +kernel)⟩
  · exact ⟨1934792203,positive 42 2 p1934792203 (by decide +kernel)⟩
  · exact ⟨2202695569,positive 21 2 p2202695569 (by decide +kernel)⟩

#print axioms positive46933

end A154258.FourSetSeparation.Inventory
