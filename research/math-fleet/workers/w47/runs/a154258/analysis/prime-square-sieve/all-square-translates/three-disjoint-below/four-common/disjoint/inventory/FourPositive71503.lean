import FourSetWitness
import FourProofP009
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive71503 : Nat.Prime 71503 ∧ FourNonempty 71503 := by
  refine ⟨p71503,?_⟩
  intro k
  fin_cases k
  · exact ⟨5112557617,positive 26 2 p5112557617 (by decide +kernel)⟩
  · exact ⟨5111332739,positive 31 3 p5111332739 (by decide +kernel)⟩
  · exact ⟨5112678029,positive 16 3 p5112678029 (by decide +kernel)⟩
  · exact ⟨4844764739,positive 42 2 p4844764739 (by decide +kernel)⟩

#print axioms positive71503

end A154258.FourSetSeparation.Inventory
