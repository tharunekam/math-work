import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_384_480 : Covered rowsAgree 384 480 :=
  scan_sound _ 384 96 (by decide +kernel)
#print axioms row_384_480

end W402.RootProbe
