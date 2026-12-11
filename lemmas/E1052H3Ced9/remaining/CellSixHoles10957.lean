import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles10957
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[33]? = some 10957 ∧
    sixHolesCells[33]? = some 0x78003ef57f7f5000007bebedadb5fab007b5d7dab76d6de8dd40077b6ef501f5d1dd6c75b5fedb5f6baefb1fdfd575bbdf5dd76ba3a838f5b7a0eebaed68eb7b6baeb7d7ffda8df5eaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b39 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 10957 0x78003ef57f7f5000007bebedadb5fab007b5d7dab76d6de8dd40077b6ef501f5d1dd6c75b5fedb5f6baefb1fdfd575bbdf5dd76ba3a838f5b7a0eebaed68eb7b6baeb7d7ffda8df5eaf5f57683ada3b5bdbdebbbddef7d5a37db6b5b39 = true := by decide +kernel

theorem closed : (searchMode 10957 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles10957
