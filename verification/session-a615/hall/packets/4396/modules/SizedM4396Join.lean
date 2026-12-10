import SizedM4396J0

namespace Cage70.Checker.Sized4396
open CageWitness.Examples
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mask4396_checked :
    checkFrom b c q4396n0 (seed 4396 true) (seed 4396 false) = true :=
  q4396n0Ok
#print axioms mask4396_checked
open Erdos64Cage35
theorem classify4396 {R : Lab → Lab → Bool}
    (h : ValidInc 35 R) (ht : HasTree 35 R) (hm : tailBlock R = maskBit 4396) :
    Supports b c R :=
  classify_mask 4396 h ht hm q4396n0 mask4396_checked
#print axioms classify4396

end Cage70.Checker.Sized4396
