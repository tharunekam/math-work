import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary5953
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[104]? = some 5953 ∧
    ordinaryCells[104]? = some 0x7bdafb5800336ebd466dfeaeba03af5418c1f5efb5d6f7f6800fb5d6c7ebab77fd47b6803ada9b75eedff6bd7fd6edef5ef76ffb7d8f7ddefaba80ded6ff6dd5f56ed28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 5953 0x7bdafb5800336ebd466dfeaeba03af5418c1f5efb5d6f7f6800fb5d6c7ebab77fd47b6803ada9b75eedff6bd7fd6edef5ef76ffb7d8f7ddefaba80ded6ff6dd5f56ed28 = true := by decide +kernel

theorem closed : (searchMode 5953 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary5953
