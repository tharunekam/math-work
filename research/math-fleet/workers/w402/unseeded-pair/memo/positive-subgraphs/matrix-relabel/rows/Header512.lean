import RootHeader

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem header_512_768 : Covered headersAgree 512 768 :=
  scan_sound _ 512 256 (by decide +kernel)
#print axioms header_512_768

end W402.RootProbe
