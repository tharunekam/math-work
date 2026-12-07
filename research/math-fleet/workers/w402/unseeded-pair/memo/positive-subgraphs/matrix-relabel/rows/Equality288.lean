import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_288_384 : Covered rowsAgree 288 384 :=
  scan_sound _ 288 96 (by decide +kernel)
#print axioms row_288_384

end W402.RootProbe
