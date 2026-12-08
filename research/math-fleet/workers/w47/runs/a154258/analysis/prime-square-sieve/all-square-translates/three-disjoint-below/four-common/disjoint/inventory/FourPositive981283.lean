import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive981283 : Nat.Prime 981283 ∧ FourNonempty 981283 := by
  refine ⟨p981283,?_⟩
  intro k
  fin_cases k
  · exact ⟨962916008279,positive 28 2 p962916008279 (by decide +kernel)⟩
  · exact ⟨962916325711,positive 14 3 p962916325711 (by decide +kernel)⟩
  · exact ⟨962916325489,positive 15 2 p962916325489 (by decide +kernel)⟩
  · exact ⟨962912801537,positive 33 2 p962912801537 (by decide +kernel)⟩

#print axioms positive981283

end A154258.FourSetSeparation.Inventory
