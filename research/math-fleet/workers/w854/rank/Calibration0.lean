import SegmentRanks

/-! Exact strict-prime ranks for the registered forward iterations. -/

namespace ForwardRanks854.Table
open ForwardRanks854 H2SegT H2WheelF
set_option maxRecDepth 250000


theorem calibration0 : verify (segTab 0 524286 (filt 24301 H2FL.FL)) 524286 0 0 [(143083,22232),(342531,52739),(524286,79325)] = true := by decide +kernel

#print axioms calibration0
end ForwardRanks854.Table
