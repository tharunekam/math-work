import PackedWorklist
open WitegForest E1052H3Ced9.PackedWorklist
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem packed_worklist_11621 :
    test .ordinary 11621 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by
  decide +kernel
theorem packed_worklist_closed_11621 : (searchMode 11621 53 .ordinary).unresolved = 0 :=
  single _ _ _ packed_worklist_11621
#print axioms packed_worklist_11621
#print axioms packed_worklist_closed_11621
