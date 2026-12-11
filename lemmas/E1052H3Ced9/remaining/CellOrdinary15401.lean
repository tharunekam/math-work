import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15401
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[468]? = some 15401 ∧
    ordinaryCells[468]? = some 0x1e0eba000e0e0fab6beffafffd575ef5d18080018fa0f7eaeb1bd7eaf7adbed4001836bdd1f6ed7df51f56dd75f747afbeaed76ba8eed7af74075ebdd13d7f5f5affbfebfed5badda3feffffaebaeb46dedef5ddefbdf5750007b07b1db5d5d75ed1bedb5f56ed30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15401 0x1e0eba000e0e0fab6beffafffd575ef5d18080018fa0f7eaeb1bd7eaf7adbed4001836bdd1f6ed7df51f56dd75f747afbeaed76ba8eed7af74075ebdd13d7f5f5affbfebfed5badda3feffffaebaeb46dedef5ddefbdf5750007b07b1db5d5d75ed1bedb5f56ed30 = true := by decide +kernel

theorem closed : (searchMode 15401 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15401
