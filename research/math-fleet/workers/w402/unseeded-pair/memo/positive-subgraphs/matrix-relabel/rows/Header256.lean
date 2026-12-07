import RootHeader

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem header_256_512 : Covered headersAgree 256 512 :=
  scan_sound _ 256 256 (by decide +kernel)
#print axioms header_256_512

end W402.RootProbe
