import RootHeader

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem header_768_1024 : Covered headersAgree 768 1024 :=
  scan_sound _ 768 256 (by decide +kernel)
#print axioms header_768_1024

end W402.RootProbe
