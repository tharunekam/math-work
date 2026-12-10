import CertificateEncoding

/-!
The entire mask4396 decision tree contains 22,633 nodes, 11,317
degree-contradiction leaves, and no positive-model leaves. Quotation
supplies ordinary natural numbers only. The proof checks the decoded
certificate independently with checkFrom and the kernel.
-/
namespace Cage70.Checker
open Erdos64Cage35 CageWitness.Examples _root_.Cage70.Checker.Composition

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mask4396Data : List Nat := eval%
  (chunks (Program.fromSeed allModelAt 96 (seed 4396 true) (seed 4396 false)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def mask4396Cert : Cert := fromChunks 96 mask4396Data

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask4396_checked :
    checkFrom b c mask4396Cert (seed 4396 true) (seed 4396 false) = true := by
  decide +kernel

theorem classify4396 {R : Lab → Lab → Bool}
    (hv : ValidInc 35 R) (ht : HasTree 35 R)
    (hm : tailBlock R = maskBit 4396) : Supports b c R :=
  classify_mask 4396 hv ht hm mask4396Cert mask4396_checked

end Cage70.Checker
#print axioms Cage70.Checker.mask4396_checked
#print axioms Cage70.Checker.classify4396
