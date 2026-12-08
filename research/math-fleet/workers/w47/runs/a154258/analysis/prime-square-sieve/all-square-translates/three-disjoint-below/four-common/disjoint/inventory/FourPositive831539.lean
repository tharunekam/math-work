import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive831539 : Nat.Prime 831539 ∧ FourNonempty 831539 := by
  refine ⟨p831539,?_⟩
  intro k
  fin_cases k
  · exact ⟨691457108509,positive 7 2 p691457108509 (by decide +kernel)⟩
  · exact ⟨691456594291,positive 29 3 p691456594291 (by decide +kernel)⟩
  · exact ⟨691457105947,positive 18 2 p691457105947 (by decide +kernel)⟩
  · exact ⟨691457097601,positive 21 2 p691457097601 (by decide +kernel)⟩

#print axioms positive831539

end A154258.FourSetSeparation.Inventory
