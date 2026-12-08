import FourSetWitness
import FourProofP010
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive118687 : Nat.Prime 118687 ∧ FourNonempty 118687 := by
  refine ⟨p118687,?_⟩
  intro k
  fin_cases k
  · exact ⟨14086603957,positive 7 2 p14086603957 (by decide +kernel)⟩
  · exact ⟨14086575311,positive 23 3 p14086575311 (by decide +kernel)⟩
  · exact ⟨14080901089,positive 34 3 p14080901089 (by decide +kernel)⟩
  · exact ⟨13818689699,positive 42 2 p13818689699 (by decide +kernel)⟩

#print axioms positive118687

end A154258.FourSetSeparation.Inventory
