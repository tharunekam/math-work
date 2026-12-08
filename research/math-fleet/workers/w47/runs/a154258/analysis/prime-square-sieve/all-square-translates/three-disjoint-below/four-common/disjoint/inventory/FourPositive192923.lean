import FourSetWitness
import FourProofP010
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive192923 : Nat.Prime 192923 ∧ FourNonempty 192923 := by
  refine ⟨p192923,?_⟩
  intro k
  fin_cases k
  · exact ⟨37219283917,positive 7 2 p37219283917 (by decide +kernel)⟩
  · exact ⟨37219283839,positive 11 3 p37219283839 (by decide +kernel)⟩
  · exact ⟨37219283329,positive 15 2 p37219283329 (by decide +kernel)⟩
  · exact ⟨37219283947,positive 6 2 p37219283947 (by decide +kernel)⟩

#print axioms positive192923

end A154258.FourSetSeparation.Inventory
