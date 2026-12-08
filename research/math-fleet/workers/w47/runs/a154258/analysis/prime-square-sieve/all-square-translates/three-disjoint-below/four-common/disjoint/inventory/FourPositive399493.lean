import FourSetWitness
import FourProofP012
import FourProofP022
import FourProofP021

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourSetSeparation.Inventory
open A154258.AdjacentEight

theorem positive399493 : Nat.Prime 399493 ∧ FourNonempty 399493 := by
  refine ⟨p399493,?_⟩
  intro k
  fin_cases k
  · exact ⟨159594656063,positive 16 2 p159594656063 (by decide +kernel)⟩
  · exact ⟨20010794603,positive 55 3 p20010794603 (by decide +kernel)⟩
  · exact ⟨159531411073,positive 39 2 p159531411073 (by decide +kernel)⟩
  · exact ⟨159594142843,positive 29 3 p159594142843 (by decide +kernel)⟩

#print axioms positive399493

end A154258.FourSetSeparation.Inventory
