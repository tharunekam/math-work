import FourSetWitness
import FourProofP014
import FourProofP024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive929417 : Nat.Prime 929417 ∧ FourNonempty 929417 := by
  refine ⟨p929417,?_⟩
  intro k
  fin_cases k
  · exact ⟨863814613621,positive 31 2 p863814613621 (by decide +kernel)⟩
  · exact ⟨863814613619,positive 31 3 p863814613619 (by decide +kernel)⟩
  · exact ⟨863801029547,positive 36 2 p863801029547 (by decide +kernel)⟩
  · exact ⟨863815959913,positive 3 2 p863815959913 (by decide +kernel)⟩

#print axioms positive929417

end A154258.FourSetSeparation.Inventory
