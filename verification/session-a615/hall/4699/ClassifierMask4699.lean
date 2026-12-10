import SizedCertificate

namespace Cage70.Checker.Sized
open Erdos64Cage35 CageWitness.Examples

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mask4699Data : Nat := eval%
  ((encode (SizedProgram.fromSeed allModelAt 96 (seed 4699 true) (seed 4699 false))).2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mask4699Cert : Cert := decode 96 mask4699Data

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask4699_checked :
    checkFrom b c mask4699Cert (seed 4699 true) (seed 4699 false) = true := by
  decide +kernel

theorem classify4699 {R : Lab → Lab → Bool}
    (hv : ValidInc 35 R) (ht : HasTree 35 R)
    (hm : tailBlock R = maskBit 4699) : Supports b c R :=
  classify_mask 4699 hv ht hm mask4699Cert mask4699_checked

end Cage70.Checker.Sized
#print axioms Cage70.Checker.Sized.mask4699_checked
#print axioms Cage70.Checker.Sized.classify4699
