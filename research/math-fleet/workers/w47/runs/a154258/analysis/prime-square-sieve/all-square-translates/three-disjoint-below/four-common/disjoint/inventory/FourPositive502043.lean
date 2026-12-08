import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive502043 : Nat.Prime 502043 ∧ FourNonempty 502043 := by
  refine ⟨p502043,?_⟩
  intro k
  fin_cases k
  · exact ⟨251881593709,positive 41 2 p251881593709 (by decide +kernel)⟩
  · exact ⟨252047173759,positive 11 3 p252047173759 (by decide +kernel)⟩
  · exact ⟨252047173249,positive 15 2 p252047173249 (by decide +kernel)⟩
  · exact ⟨252047173867,positive 6 2 p252047173867 (by decide +kernel)⟩

#print axioms positive502043

end A154258.FourSetSeparation.Inventory
