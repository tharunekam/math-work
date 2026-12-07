import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_672_768 : Covered rowsAgree 672 768 :=
  scan_sound _ 672 96 (by decide +kernel)
#print axioms row_672_768

end W402.RootProbe
