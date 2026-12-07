import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_0_96 : Covered rowsAgree 0 96 :=
  scan_sound _ 0 96 (by decide +kernel)
#print axioms row_0_96

end W402.RootProbe
