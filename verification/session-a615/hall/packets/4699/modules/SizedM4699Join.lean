import SizedM4699J0

namespace Cage70.Checker.Sized
open CageWitness.Examples
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mask4699_checked :
    checkFrom b c q4699n0 (seed 4699 true) (seed 4699 false) = true :=
  q4699n0Ok
#print axioms mask4699_checked
open Erdos64Cage35
theorem classify4699 {R : Lab → Lab → Bool}
    (h : ValidInc 35 R) (ht : HasTree 35 R) (hm : tailBlock R = maskBit 4699) :
    Supports b c R :=
  classify_mask 4699 h ht hm q4699n0 mask4699_checked
#print axioms classify4699

end Cage70.Checker.Sized
