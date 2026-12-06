import SegmentRanks

/-! Exact strict-prime ranks for the registered forward iterations. -/

namespace ForwardRanks854.Table
open ForwardRanks854 H2SegT H2WheelF
set_option maxRecDepth 250000


theorem calibration100 : verify (segTab 52428600 524286 (filt 12288 H2FL.FL)) 524286 0 6022289 [(524286,6079010)] = true := by decide +kernel

#print axioms calibration100
end ForwardRanks854.Table
