import SegmentRanks

/-! Exact strict-prime ranks for the registered forward iterations. -/

namespace ForwardRanks854.Table
open ForwardRanks854 H2SegT H2WheelF
set_option maxRecDepth 250000


theorem calibration282 : verify (segTab 147848652 524286 (filt 20480 H2FL.FL)) 524286 0 16029116 [(524286,16082927)] = true := by decide +kernel

#print axioms calibration282
end ForwardRanks854.Table
