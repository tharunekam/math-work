import CornerFastCoverOneReview

/-! Three further covers and two nearby primitive rows; six pilot rows total. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294 Std.Sat
namespace Packing35.CornerFastCoverPilotReview

def smallRows : List (Nat × Nat) := [(1,8193),(3,2),(7,16777220),(23,33554440),(23484,2684355136)]

theorem cover_small_checked :
    smallRows.all (fun row =>
      CornerFastIncidenceReview.fastCheck row.2 (actualInput row.1)) = true := by
  decide +kernel

theorem cover_small_physical {F : Family} (packing : IsPacking 35 F)
    (i w : Nat) (member : (i,w) ∈ smallRows) :
    (actualInput i).eval (CornerIncidenceReview.physical F) = true := by
  apply CornerFastIncidenceReview.fastCheck_sound packing w (actualInput i) _
    (CornerIncidenceReview.physical F) (fun _ _ => rfl)
  exact List.all_eq_true.mp cover_small_checked (i,w) member

#print axioms cover_small_checked
#print axioms cover_small_physical
end Packing35.CornerFastCoverPilotReview
