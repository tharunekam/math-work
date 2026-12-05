import FormalConjectures.Other.Rule30
import FourFrequency

namespace Rule30

theorem fourColumn_of_center_balance (n E : Nat)
    (balance : n≤2*Rule30FourFrequency.leftWhites state 0 n+E) :
    13*n≤8*FourStrip.whiteCount state 0 n+12+E :=
  Rule30FourFrequency.strip_of_left_balance state (fun _ _=>rfl) n E 0 balance

end Rule30
#print axioms Rule30.fourColumn_of_center_balance
