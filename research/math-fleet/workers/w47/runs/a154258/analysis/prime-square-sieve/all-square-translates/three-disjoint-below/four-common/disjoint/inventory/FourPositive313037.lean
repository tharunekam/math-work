import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive313037 : Nat.Prime 313037 ∧ FourNonempty 313037 := by
  refine ⟨p313037,?_⟩
  intro k
  fin_cases k
  · exact ⟨97986460483,positive 34 2 p97986460483 (by decide +kernel)⟩
  · exact ⟨97992134711,positive 23 3 p97992134711 (by decide +kernel)⟩
  · exact ⟨97977233027,positive 36 2 p97977233027 (by decide +kernel)⟩
  · exact ⟨97991966977,positive 27 2 p97991966977 (by decide +kernel)⟩

#print axioms positive313037

end A154258.FourSetSeparation.Inventory
