import FourSetWitness
import FourProofP013
import FourProofP023
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive650107 : Nat.Prime 650107 ∧ FourNonempty 650107 := by
  refine ⟨p650107,?_⟩
  intro k
  fin_cases k
  · exact ⟨422638990057,positive 26 2 p422638990057 (by decide +kernel)⟩
  · exact ⟨422473531307,positive 41 3 p422473531307 (by decide +kernel)⟩
  · exact ⟨57203815297,positive 57 2 p57203815297 (by decide +kernel)⟩
  · exact ⟨422639100529,positive 21 2 p422639100529 (by decide +kernel)⟩

#print axioms positive650107

end A154258.FourSetSeparation.Inventory
