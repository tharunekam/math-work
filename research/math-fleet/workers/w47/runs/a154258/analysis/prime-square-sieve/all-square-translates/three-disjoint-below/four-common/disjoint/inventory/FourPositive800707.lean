import FourSetWitness
import FourProofP013
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive800707 : Nat.Prime 800707 ∧ FourNonempty 800707 := by
  refine ⟨p800707,?_⟩
  intro k
  fin_cases k
  · exact ⟨641130353581,positive 31 2 p641130353581 (by decide +kernel)⟩
  · exact ⟨641131695667,positive 19 3 p641131695667 (by decide +kernel)⟩
  · exact ⟨641116769507,positive 36 2 p641116769507 (by decide +kernel)⟩
  · exact ⟨641131699867,positive 6 2 p641131699867 (by decide +kernel)⟩

#print axioms positive800707

end A154258.FourSetSeparation.Inventory
