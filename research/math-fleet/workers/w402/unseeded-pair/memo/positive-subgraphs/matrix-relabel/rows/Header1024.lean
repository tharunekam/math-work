import RootHeader

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem header_1024_1064 : Covered headersAgree 1024 1064 :=
  scan_sound _ 1024 40 (by decide +kernel)
#print axioms header_1024_1064

end W402.RootProbe
