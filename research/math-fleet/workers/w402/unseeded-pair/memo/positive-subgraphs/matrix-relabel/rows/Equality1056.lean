import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_1056_1063 : Covered rowsAgree 1056 1063 :=
  scan_sound _ 1056 7 (by decide +kernel)
#print axioms row_1056_1063

end W402.RootProbe
