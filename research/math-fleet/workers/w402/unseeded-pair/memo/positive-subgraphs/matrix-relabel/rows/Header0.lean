import RootHeader

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem header_0_256 : Covered headersAgree 0 256 :=
  scan_sound _ 0 256 (by decide +kernel)
#print axioms header_0_256

end W402.RootProbe
