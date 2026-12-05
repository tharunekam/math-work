import W99FixedBoundary

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W99.Fixed17

def fullCertificate : SevenFixed.SharpCert :=
  tree boundary 42 [17, 23, 137, 547] 3

theorem fullChecked :
    SevenFixedStrong.sharpCheck (anchor := 17) [] 42 [17, 23, 137, 547] 3
      fullCertificate = true := by
  decide +kernel

end W99.Fixed17

#print axioms W99.Fixed17.fullChecked
