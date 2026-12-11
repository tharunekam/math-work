import PureNumericDefault

/-! Original packed test for ordinary row 16229, session sess-20261211-2240-ced9. -/
open WitegForest WitegNumericInstructions WitegRejectedCover
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
namespace E1052H3Ced9.Literal16229
theorem position : (ordinaryRows.zip ordinaryCells)[498]? = some (16229,0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27) := by
  decide +kernel
theorem accepted : test .ordinary 16229 0xf01f6badbf5d5b6ed1d6d1b7b7bd777bef7d5a37db6b5b27 = true := by
  decide +kernel
theorem closed : (searchMode 16229 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted
#print axioms position
#print axioms accepted
#print axioms closed
end E1052H3Ced9.Literal16229
