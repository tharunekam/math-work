import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary11821
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[320]? = some 11821 ∧
    ordinaryCells[320]? = some 0xdc01d7da0eddf575d757f5d7bebab75daf6bb68eb68ddabbb7b7aeef77bdf568ed7db6b5b28 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 11821 0xdc01d7da0eddf575d757f5d7bebab75daf6bb68eb68ddabbb7b7aeef77bdf568ed7db6b5b28 = true := by decide +kernel

theorem closed : (searchMode 11821 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary11821
