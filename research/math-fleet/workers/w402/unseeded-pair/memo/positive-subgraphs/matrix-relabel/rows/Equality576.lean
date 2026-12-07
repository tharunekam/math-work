import RootEquality

namespace W402.RootProbe

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_576_672 : Covered rowsAgree 576 672 :=
  scan_sound _ 576 96 (by decide +kernel)
#print axioms row_576_672

end W402.RootProbe
