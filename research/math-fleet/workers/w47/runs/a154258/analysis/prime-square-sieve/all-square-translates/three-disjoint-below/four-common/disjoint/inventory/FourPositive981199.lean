import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive981199 : Nat.Prime 981199 ∧ FourNonempty 981199 := by
  refine ⟨p981199,?_⟩
  intro k
  fin_cases k
  · exact ⟨962750131333,positive 31 2 p962750131333 (by decide +kernel)⟩
  · exact ⟨962751477223,positive 14 3 p962751477223 (by decide +kernel)⟩
  · exact ⟨962745774721,positive 34 3 p962745774721 (by decide +kernel)⟩
  · exact ⟨962751281209,positive 27 2 p962751281209 (by decide +kernel)⟩

#print axioms positive981199

end A154258.FourSetSeparation.Inventory
