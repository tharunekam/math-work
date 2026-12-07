import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_960_1056 : Covered rowsAgree 960 1056 :=
  scan_sound _ 960 96 (by decide +kernel)
#print axioms row_960_1056

end W402.RootProbe
