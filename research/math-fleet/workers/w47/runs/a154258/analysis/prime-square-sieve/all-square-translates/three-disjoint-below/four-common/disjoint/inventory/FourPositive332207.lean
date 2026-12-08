import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive332207 : Nat.Prime 332207 ∧ FourNonempty 332207 := by
  refine ⟨p332207,?_⟩
  intro k
  fin_cases k
  · exact ⟨110361490829,positive 8 2 p110361490829 (by decide +kernel)⟩
  · exact ⟨110361490471,positive 14 3 p110361490471 (by decide +kernel)⟩
  · exact ⟨110361415831,positive 25 3 p110361415831 (by decide +kernel)⟩
  · exact ⟨110361490867,positive 6 2 p110361490867 (by decide +kernel)⟩

#print axioms positive332207

end A154258.FourSetSeparation.Inventory
