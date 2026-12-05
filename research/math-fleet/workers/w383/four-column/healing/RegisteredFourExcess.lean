import FormalConjectures.Other.Rule30
import FourExcess

namespace Rule30

theorem fourColumn_unbounded_excess (q n : Nat) (large : 16*2^(19*q+309)≤n) :
    11*n+q≤7*FourStrip.whiteCount state 0 n := by
  apply Rule30FourExcess.unbounded_excess state (fun _ _=>rfl) _ q n large
  intro j hj
  change decide (j=0)=false
  simp [ne_of_lt hj]

end Rule30
#print axioms Rule30.fourColumn_unbounded_excess
