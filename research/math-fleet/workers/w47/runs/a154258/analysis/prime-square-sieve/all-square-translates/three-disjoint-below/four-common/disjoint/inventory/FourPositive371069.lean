import FourSetWitness
import FourProofP012
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive371069 : Nat.Prime 371069 ∧ FourNonempty 371069 := by
  refine ⟨p371069,?_⟩
  intro k
  fin_cases k
  · exact ⟨137692202749,positive 7 2 p137692202749 (by decide +kernel)⟩
  · exact ⟨137692202383,positive 14 3 p137692202383 (by decide +kernel)⟩
  · exact ⟨137692196003,positive 20 3 p137692196003 (by decide +kernel)⟩
  · exact ⟨137688678209,positive 33 2 p137688678209 (by decide +kernel)⟩

#print axioms positive371069

end A154258.FourSetSeparation.Inventory
