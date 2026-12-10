import HallM4732J5
import ClassifierCertificateBridge

namespace Cage70.Checker
open CageWitness.Examples
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem verifiedHall4732 :
    checkFromHall b c hall4732n0 (seed 4732 true) (seed 4732 false) = true :=
  hall4732n0Ok
#print axioms verifiedHall4732
theorem existsHall4732 :
    ∃ cert : HallCert, checkFromHall b c cert (seed 4732 true) (seed 4732 false) = true :=
  ⟨hall4732n0, verifiedHall4732⟩
#print axioms existsHall4732
open Erdos64Cage35
theorem classify4732 {R : Lab → Lab → Bool}
    (h : ValidInc 35 R) (ht : HasTree 35 R) (hm : tailBlock R = maskBit 4732) :
    Supports b c R :=
  classify_mask_hall 4732 h ht hm hall4732n0 verifiedHall4732
#print axioms classify4732

end Cage70.Checker
