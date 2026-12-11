import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary3461
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[28]? = some 3461 ∧
    ordinaryCells[28]? = some 0x3c007df51db475f7d7d75f57dad80368e8ebaebdfd1dfd7fd57fdab603d0013d07f575d0063b7aeefe83ea0def7401dd07abd0063bbdfd1defbfeffbfeab6fb68ebad1beaeedf77aeef77bdf568ed7db6b5b2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 3461 0x3c007df51db475f7d7d75f57dad80368e8ebaebdfd1dfd7fd57fdab603d0013d07f575d0063b7aeefe83ea0def7401dd07abd0063bbdfd1defbfeffbfeab6fb68ebad1beaeedf77aeef77bdf568ed7db6b5b2f = true := by decide +kernel

theorem closed : (searchMode 3461 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary3461
