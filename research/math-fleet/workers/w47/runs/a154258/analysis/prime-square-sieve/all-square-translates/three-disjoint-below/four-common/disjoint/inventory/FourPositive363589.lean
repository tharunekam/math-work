import FourSetWitness
import FourProofP012
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive363589 : Nat.Prime 363589 ∧ FourNonempty 363589 := by
  refine ⟨p363589,?_⟩
  intro k
  fin_cases k
  · exact ⟨132195614653,positive 31 2 p132195614653 (by decide +kernel)⟩
  · exact ⟨132196446691,positive 29 3 p132196446691 (by decide +kernel)⟩
  · exact ⟨132196959941,positive 16 3 p132196959941 (by decide +kernel)⟩
  · exact ⟨132133714961,positive 39 2 p132133714961 (by decide +kernel)⟩

#print axioms positive363589

end A154258.FourSetSeparation.Inventory
