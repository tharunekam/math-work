import DirectCheck

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace SevenHigh.AutomaticCutoff.DirectInitial
open SevenHigh.AutomaticCutoff.Direct

def holes : List (List Nat × Nat) := [([5,23,137,547],6)]

theorem traversed : check (boundarySelector 16) holes 12 [23,137,547] 3 = true := by decide +kernel

theorem certificate_checked : SevenHighStrong.sharpCheck holes 12 [23,137,547] 3
    (cert (boundarySelector 16) holes 12 [23,137,547] 3) = true :=
  checked _ _ _ _ _ traversed

end SevenHigh.AutomaticCutoff.DirectInitial
#print axioms SevenHigh.AutomaticCutoff.DirectInitial.traversed
#print axioms SevenHigh.AutomaticCutoff.DirectInitial.certificate_checked
