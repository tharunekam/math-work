import lemmas.E1052Session941d.Row670.Final

/-!
Independent literal contract for original H3 packet670, ordinary index84/base5309.
Session: sess-20261214-0559-941d.
These statements reproduce the original source signature independently of the
inferred types of the new proofs. Original source and authorship are retained.
-/

namespace E1052Session941d.Row670Literal

open WitegForest WitegNumericInstructions WitegRejectedCover

theorem position_literal :
    ordinaryRows[84]? = some 5309 ∧
    ordinaryCells[84]? = some 0x1e000ef7d406e3dfdafefeabdeb4757da0db68faebeda3eaeeddfeba803a3a375d7a3afeffaea3aebd7add77aeaed7d5da0eeabbb4043d7fffa80ffaa3ab53feaffaaf57a021df5f6ea3af7d7575bfffdffff5ffff5d5f7d7d47da3ff404f1feffaffaebfebfedfd7dfdff5751f56bdbdebbbddef7d5a37db6b5b36 :=
  E1052Session941d.Row670.position

theorem accepted_literal :
    test .ordinary 5309 0x1e000ef7d406e3dfdafefeabdeb4757da0db68faebeda3eaeeddfeba803a3a375d7a3afeffaea3aebd7add77aeaed7d5da0eeabbb4043d7fffa80ffaa3ab53feaffaaf57a021df5f6ea3af7d7575bfffdffff5ffff5d5f7d7d47da3ff404f1feffaffaebfebfedfd7dfdff5751f56bdbdebbbddef7d5a37db6b5b36 = true :=
  E1052Session941d.Row670.accepted

theorem closed_literal :
    (searchMode 5309 53 .ordinary).unresolved = 0 :=
  E1052Session941d.Row670.closed

end E1052Session941d.Row670Literal
