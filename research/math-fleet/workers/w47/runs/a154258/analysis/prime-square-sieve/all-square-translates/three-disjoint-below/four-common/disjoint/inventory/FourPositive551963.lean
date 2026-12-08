import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive551963 : Nat.Prime 551963 ∧ FourNonempty 551963 := by
  refine ⟨p551963,?_⟩
  intro k
  fin_cases k
  · exact ⟨304663124713,positive 23 2 p304663124713 (by decide +kernel)⟩
  · exact ⟨296884411319,positive 49 3 p296884411319 (by decide +kernel)⟩
  · exact ⟨304599907393,positive 39 2 p304599907393 (by decide +kernel)⟩
  · exact ⟨304663153387,positive 6 2 p304663153387 (by decide +kernel)⟩

#print axioms positive551963

end A154258.FourSetSeparation.Inventory
