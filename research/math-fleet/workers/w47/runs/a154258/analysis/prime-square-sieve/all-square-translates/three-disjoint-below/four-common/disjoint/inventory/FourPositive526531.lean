import FourSetWitness
import FourProofP012
import FourProofP023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive526531 : Nat.Prime 526531 ∧ FourNonempty 526531 := by
  refine ⟨p526531,?_⟩
  intro k
  fin_cases k
  · exact ⟨277234818937,positive 25 2 p277234818937 (by decide +kernel)⟩
  · exact ⟨269456151911,positive 49 3 p269456151911 (by decide +kernel)⟩
  · exact ⟨277234892371,positive 17 3 p277234892371 (by decide +kernel)⟩
  · exact ⟨277234061947,positive 30 2 p277234061947 (by decide +kernel)⟩

#print axioms positive526531

end A154258.FourSetSeparation.Inventory
