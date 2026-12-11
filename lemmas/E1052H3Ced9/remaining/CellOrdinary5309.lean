import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5309
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[84]? = some 5309 ∧
    ordinaryCells[84]? = some 0x1e000ef7d406e3dfdafefeabdeb4757da0db68faebeda3eaeeddfeba803a3a375d7a3afeffaea3aebd7add77aeaed7d5da0eeabbb4043d7fffa80ffaa3ab53feaffaaf57a021df5f6ea3af7d7575bfffdffff5ffff5d5f7d7d47da3ff404f1feffaffaebfebfedfd7dfdff5751f56bdbdebbbddef7d5a37db6b5b36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5309 0x1e000ef7d406e3dfdafefeabdeb4757da0db68faebeda3eaeeddfeba803a3a375d7a3afeffaea3aebd7add77aeaed7d5da0eeabbb4043d7fffa80ffaa3ab53feaffaaf57a021df5f6ea3af7d7575bfffdffff5ffff5d5f7d7d47da3ff404f1feffaffaebfebfedfd7dfdff5751f56bdbdebbbddef7d5a37db6b5b36 = true := by decide +kernel

theorem closed : (searchMode 5309 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5309
