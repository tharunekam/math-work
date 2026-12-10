import Mask4396Encoding

namespace Cage70.Checker.Sized4396
open Erdos64Cage35 CageWitness.Examples

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mask4396Data : Nat := eval%
  ((encode (Program.fromSeed allModelAt 96 (seed 4396 true) (seed 4396 false))).2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mask4396Cert : Cert := decode 96 mask4396Data

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask4396_checked :
    checkFrom b c mask4396Cert (seed 4396 true) (seed 4396 false) = true := by
  decide +kernel

theorem classify4396 {R : Lab → Lab → Bool}
    (hv : ValidInc 35 R) (ht : HasTree 35 R)
    (hm : tailBlock R = maskBit 4396) : Supports b c R :=
  classify_mask 4396 hv ht hm mask4396Cert mask4396_checked

end Cage70.Checker.Sized4396
#print axioms Cage70.Checker.Sized4396.mask4396_checked
#print axioms Cage70.Checker.Sized4396.classify4396
