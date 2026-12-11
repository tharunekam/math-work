import WorklistCache
import bank11621
open WitegForest E1052H3Ced9.WorklistCache E1052H3Ced9.Computation
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem worklist_cached_11621 :
    E1052H3Ced9.WorklistCache.test bank11621 .ordinary 11621 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b28 = true := by
  decide +kernel
theorem worklist_cached_closed_11621 : (searchMode 11621 53 .ordinary).unresolved = 0 :=
  E1052H3Ced9.WorklistCache.single _ bank11621_checked _ _ _ worklist_cached_11621
#print axioms worklist_cached_11621
#print axioms worklist_cached_closed_11621
