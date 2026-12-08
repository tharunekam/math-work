import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive307939 : Nat.Prime 307939 ∧ FourNonempty 307939 := by
  refine ⟨p307939,?_⟩
  intro k
  fin_cases k
  · exact ⟨94826427701,positive 8 2 p94826427701 (by decide +kernel)⟩
  · exact ⟨94826306327,positive 26 3 p94826306327 (by decide +kernel)⟩
  · exact ⟨94826425147,positive 18 2 p94826425147 (by decide +kernel)⟩
  · exact ⟨94825595707,positive 30 2 p94825595707 (by decide +kernel)⟩

#print axioms positive307939

end A154258.FourSetSeparation.Inventory
