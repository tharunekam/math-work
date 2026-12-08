import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive604313 : Nat.Prime 604313 ∧ FourNonempty 604313 := by
  refine ⟨p604313,?_⟩
  intro k
  fin_cases k
  · exact ⟨365194200983,positive 16 2 p365194200983 (by decide +kernel)⟩
  · exact ⟨365194191017,positive 21 4 p365194191017 (by decide +kernel)⟩
  · exact ⟨365194201369,positive 15 2 p365194201369 (by decide +kernel)⟩
  · exact ⟨365194199411,positive 18 2 p365194199411 (by decide +kernel)⟩

#print axioms positive604313

end A154258.FourSetSeparation.Inventory
