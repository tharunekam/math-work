import W51ShieldTable

/-! Calibration includes the first and last 256 state words, a middle
interval, and a word with the extremal universal rank. -/

namespace W51.ShieldCalibration
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem first : allIn (lawful rank) 8 0 = true := by decide +kernel
theorem middle : allIn (lawful rank) 8 131072 = true := by decide +kernel
theorem last : allIn (lawful rank) 8 261888 = true := by decide +kernel
theorem extremal : rank 69 = 44 := by decide +kernel

#print axioms first
#print axioms middle
#print axioms last
#print axioms extremal
end W51.ShieldCalibration
