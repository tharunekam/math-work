import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_768_864 : Covered rowsAgree 768 864 :=
  scan_sound _ 768 96 (by decide +kernel)
#print axioms row_768_864

end W402.RootProbe
