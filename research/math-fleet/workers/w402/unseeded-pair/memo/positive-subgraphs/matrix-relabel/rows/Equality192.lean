import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_192_288 : Covered rowsAgree 192 288 :=
  scan_sound _ 192 96 (by decide +kernel)
#print axioms row_192_288

end W402.RootProbe
