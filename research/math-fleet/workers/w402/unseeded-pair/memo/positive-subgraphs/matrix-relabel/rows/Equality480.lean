import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_480_576 : Covered rowsAgree 480 576 :=
  scan_sound _ 480 96 (by decide +kernel)
#print axioms row_480_576

end W402.RootProbe
