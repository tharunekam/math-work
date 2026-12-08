import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive911003 : Nat.Prime 911003 ∧ FourNonempty 911003 := by
  refine ⟨p911003,?_⟩
  intro k
  fin_cases k
  · exact ⟨829926465997,positive 7 2 p829926465997 (by decide +kernel)⟩
  · exact ⟨829926465631,positive 14 3 p829926465631 (by decide +kernel)⟩
  · exact ⟨829926465409,positive 15 2 p829926465409 (by decide +kernel)⟩
  · exact ⟨829926463451,positive 18 2 p829926463451 (by decide +kernel)⟩

#print axioms positive911003

end A154258.FourSetSeparation.Inventory
