import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_96_192 : Covered rowsAgree 96 192 :=
  scan_sound _ 96 96 (by decide +kernel)
#print axioms row_96_192

end W402.RootProbe
