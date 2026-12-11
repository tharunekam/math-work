import Worklist
open WitegForest E1052H3Ced9.Worklist
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem worklist_11621 : test .ordinary 11621 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by
  decide +kernel
theorem worklist_closed_11621 : (searchMode 11621 53 .ordinary).unresolved = 0 :=
  single _ _ _ worklist_11621
#print axioms worklist_11621
#print axioms worklist_closed_11621
