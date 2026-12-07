import FormalConjectures.Other.Rule30
import FourPareto

/-! Weighted four-column estimates for the registered singleton orbit under a center balance hypothesis. -/

namespace Rule30

theorem fourColumn_of_center_balance (n E : Nat)
    (balance : n≤2*Rule30FourFrequency.leftWhites state 0 n+E) :
    13*n≤8*FourStrip.whiteCount state 0 n+12+E :=
  Rule30FourFrequency.strip_of_left_balance state (fun _ _=>rfl) n E 0 balance

theorem fourColumn_pareto_of_center_balance (n E : Nat)
    (balance : n≤2*Rule30FourFrequency.leftWhites state 0 n+E) :
    5*n≤3*FourStrip.whiteCount state 0 n+4+E :=
  Rule30FourPareto.strip_of_left_balance state (fun _ _=>rfl) n E 0 balance

end Rule30
#print axioms Rule30.fourColumn_of_center_balance
#print axioms Rule30.fourColumn_pareto_of_center_balance
