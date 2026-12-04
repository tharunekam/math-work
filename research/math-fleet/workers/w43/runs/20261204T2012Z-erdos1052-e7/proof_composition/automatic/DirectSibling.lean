import DirectCheck

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

namespace SevenHigh.AutomaticCutoff.DirectSibling
open SevenHigh.AutomaticCutoff.Direct

def X := [19,11,7,5,23,137,547]

theorem traversed : check (boundarySelector 16) [] 24 X 20 = true := by decide +kernel

theorem certificate_checked : SevenHighStrong.sharpCheck [] 24 X 20
    (cert (boundarySelector 16) [] 24 X 20) = true :=
  checked _ _ _ _ _ traversed

end SevenHigh.AutomaticCutoff.DirectSibling
#print axioms SevenHigh.AutomaticCutoff.DirectSibling.traversed
#print axioms SevenHigh.AutomaticCutoff.DirectSibling.certificate_checked
