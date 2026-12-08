import FourSetWitness
import FourProofP011
import FourProofP022

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive290047 : Nat.Prime 290047 ∧ FourNonempty 290047 := by
  refine ⟨p290047,?_⟩
  intro k
  fin_cases k
  · exact ⟨84127140817,positive 26 2 p84127140817 (by decide +kernel)⟩
  · exact ⟨84123737609,positive 33 5 p84123737609 (by decide +kernel)⟩
  · exact ⟨84112331867,positive 36 2 p84112331867 (by decide +kernel)⟩
  · exact ⟨84127262227,positive 6 2 p84127262227 (by decide +kernel)⟩

#print axioms positive290047

end A154258.FourSetSeparation.Inventory
