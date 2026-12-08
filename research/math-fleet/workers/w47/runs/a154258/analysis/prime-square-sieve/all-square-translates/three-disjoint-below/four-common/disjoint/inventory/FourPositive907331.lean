import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive907331 : Nat.Prime 907331 ∧ FourNonempty 907331 := by
  refine ⟨p907331,?_⟩
  intro k
  fin_cases k
  · exact ⟨823249543549,positive 7 2 p823249543549 (by decide +kernel)⟩
  · exact ⟨823249543183,positive 14 3 p823249543183 (by decide +kernel)⟩
  · exact ⟨823234613219,positive 36 2 p823234613219 (by decide +kernel)⟩
  · exact ⟨823249543579,positive 6 2 p823249543579 (by decide +kernel)⟩

#print axioms positive907331

end A154258.FourSetSeparation.Inventory
