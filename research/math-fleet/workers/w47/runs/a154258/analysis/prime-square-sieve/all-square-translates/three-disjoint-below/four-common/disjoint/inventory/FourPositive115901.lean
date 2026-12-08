import FourSetWitness
import FourProofP010
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive115901 : Nat.Prime 115901 ∧ FourNonempty 115901 := by
  refine ⟨p115901,?_⟩
  intro k
  fin_cases k
  · exact ⟨13330707647,positive 40 2 p13330707647 (by decide +kernel)⟩
  · exact ⟨13433041423,positive 14 3 p13433041423 (by decide +kernel)⟩
  · exact ⟨13433039227,positive 18 2 p13433039227 (by decide +kernel)⟩
  · exact ⟨13432209787,positive 30 2 p13432209787 (by decide +kernel)⟩

#print axioms positive115901

end A154258.FourSetSeparation.Inventory
