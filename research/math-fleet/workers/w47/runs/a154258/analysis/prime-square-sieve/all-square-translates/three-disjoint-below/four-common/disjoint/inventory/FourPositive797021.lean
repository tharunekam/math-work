import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive797021 : Nat.Prime 797021 ∧ FourNonempty 797021 := by
  refine ⟨p797021,?_⟩
  intro k
  fin_cases k
  · exact ⟨635242474201,positive 13 4 p635242474201 (by decide +kernel)⟩
  · exact ⟨635236771553,positive 34 3 p635236771553 (by decide +kernel)⟩
  · exact ⟨635242428083,positive 24 2 p635242428083 (by decide +kernel)⟩
  · exact ⟨614877463393,positive 51 2 p614877463393 (by decide +kernel)⟩

#print axioms positive797021

end A154258.FourSetSeparation.Inventory
