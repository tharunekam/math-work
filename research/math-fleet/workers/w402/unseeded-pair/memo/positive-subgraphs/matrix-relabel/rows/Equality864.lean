import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_864_960 : Covered rowsAgree 864 960 :=
  scan_sound _ 864 96 (by decide +kernel)
#print axioms row_864_960

end W402.RootProbe
