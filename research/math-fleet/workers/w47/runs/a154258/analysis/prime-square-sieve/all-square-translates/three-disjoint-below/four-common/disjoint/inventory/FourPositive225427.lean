import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive225427 : Nat.Prime 225427 ∧ FourNonempty 225427 := by
  refine ⟨p225427,?_⟩
  intro k
  fin_cases k
  · exact ⟨50817332317,positive 7 2 p50817332317 (by decide +kernel)⟩
  · exact ⟨50817332239,positive 11 3 p50817332239 (by decide +kernel)⟩
  · exact ⟨50817332333,positive 4 3 p50817332333 (by decide +kernel)⟩
  · exact ⟨50817332353,positive 3 2 p50817332353 (by decide +kernel)⟩

#print axioms positive225427

end A154258.FourSetSeparation.Inventory
