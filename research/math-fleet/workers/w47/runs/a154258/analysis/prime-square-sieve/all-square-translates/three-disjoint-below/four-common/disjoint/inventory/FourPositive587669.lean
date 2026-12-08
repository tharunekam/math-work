import FourSetWitness
import FourProofP013
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive587669 : Nat.Prime 587669 ∧ FourNonempty 587669 := by
  refine ⟨p587669,?_⟩
  intro k
  fin_cases k
  · exact ⟨345252519407,positive 40 2 p345252519407 (by decide +kernel)⟩
  · exact ⟨345354835849,positive 22 3 p345354835849 (by decide +kernel)⟩
  · exact ⟨345339923219,positive 36 2 p345339923219 (by decide +kernel)⟩
  · exact ⟨345354842641,positive 21 2 p345354842641 (by decide +kernel)⟩

#print axioms positive587669

end A154258.FourSetSeparation.Inventory
