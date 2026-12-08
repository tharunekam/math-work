import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive685637 : Nat.Prime 685637 ∧ FourNonempty 685637 := by
  refine ⟨p685637,?_⟩
  intro k
  fin_cases k
  · exact ⟨470098095749,positive 8 2 p470098095749 (by decide +kernel)⟩
  · exact ⟨470073937951,positive 37 3 p470073937951 (by decide +kernel)⟩
  · exact ⟨470098094789,positive 16 3 p470098094789 (by decide +kernel)⟩
  · exact ⟨470098084849,positive 21 2 p470098084849 (by decide +kernel)⟩

#print axioms positive685637

end A154258.FourSetSeparation.Inventory
