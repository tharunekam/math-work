import WorklistCache
import bankGlobal512
open WitegForest E1052H3Ced9.Computation
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
namespace E1052H3Ced9.Closed4297
theorem accepted : E1052H3Ced9.WorklistCache.test bankGlobal512 .ordinary 4297 0x1e0031befb5ddb75f560ebd7fdff756dbb47df57df56d1b7b7bd777bef7d5a37db6b5b2c = true := by
  decide +kernel
theorem closed : (searchMode 4297 53 .ordinary).unresolved = 0 :=
  E1052H3Ced9.WorklistCache.single _ bankGlobal512_checked _ _ _ accepted
#print axioms accepted
#print axioms closed
end E1052H3Ced9.Closed4297
