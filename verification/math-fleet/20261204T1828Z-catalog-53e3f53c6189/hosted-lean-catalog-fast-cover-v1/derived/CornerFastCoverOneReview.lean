import CornerFastIncidenceReview
import CatalogInput35

/-! One exact cover row and its closed physical packing interpretation. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerFastCoverPilotReview

def actualInput (i : Nat) : CNF.Clause Nat :=
  CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get i)

theorem cover_one_checked :
    CornerFastIncidenceReview.fastCheck 0 (actualInput 0) = true := by
  decide +kernel

theorem cover_one_physical {F : Family} (packing : IsPacking 35 F) :
    (actualInput 0).eval (CornerIncidenceReview.physical F) = true := by
  exact CornerFastIncidenceReview.fastCheck_sound packing 0 (actualInput 0)
    cover_one_checked (CornerIncidenceReview.physical F) (fun _ _ => rfl)

#print axioms cover_one_checked
#print axioms cover_one_physical
end Packing35.CornerFastCoverPilotReview
