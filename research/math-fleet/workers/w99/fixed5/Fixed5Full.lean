import Fixed5Boundary

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W99.Fixed5

def fullCertificate : SevenFixed.SharpCert :=
  tree boundary 38 [5, 23, 137, 547] 3

theorem fullChecked :
    SevenFixedStrong.sharpCheck (anchor := 5) [] 38 [5, 23, 137, 547] 3
      fullCertificate = true := by
  decide +kernel

end W99.Fixed5

#print axioms W99.Fixed5.fullChecked
