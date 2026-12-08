import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive259733 : Nat.Prime 259733 ∧ FourNonempty 259733 := by
  refine ⟨p259733,?_⟩
  intro k
  fin_cases k
  · exact ⟨67461231269,positive 8 2 p67461231269 (by decide +kernel)⟩
  · exact ⟨67461231199,positive 11 3 p67461231199 (by decide +kernel)⟩
  · exact ⟨67461156271,positive 25 3 p67461156271 (by decide +kernel)⟩
  · exact ⟨67461034897,positive 27 2 p67461034897 (by decide +kernel)⟩

#print axioms positive259733

end A154258.FourSetSeparation.Inventory
