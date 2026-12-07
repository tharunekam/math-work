import Positive22
import HighNearSemantics

namespace FourTermInterval.HighNear

private def positiveIsListed (i : Nat) : Bool :=
  match selectedRule i with
  | .ap _ _ => true
  | .positive p _ => Positive22.member p

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem all_listed : (List.range 2796).all positiveIsListed = true := by decide +kernel

theorem routed_to_positive {s : Nat → Bool} (found : Routed s) :
    ∃ p, Positive22.member p = true ∧ Contains s p := by
  obtain ⟨i,p,w,h,sub⟩ := found
  have listed := List.all_eq_true.mp all_listed i.val (List.mem_range.mpr i.isLt)
  exact ⟨p,by simpa only [positiveIsListed,h] using listed,sub⟩

end FourTermInterval.HighNear
