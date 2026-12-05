import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page112 : allIn (lawful rank) 10 114688 = true := by decide +kernel
theorem page113 : allIn (lawful rank) 10 115712 = true := by decide +kernel
theorem page114 : allIn (lawful rank) 10 116736 = true := by decide +kernel
theorem page115 : allIn (lawful rank) 10 117760 = true := by decide +kernel
theorem page116 : allIn (lawful rank) 10 118784 = true := by decide +kernel
theorem page117 : allIn (lawful rank) 10 119808 = true := by decide +kernel
theorem page118 : allIn (lawful rank) 10 120832 = true := by decide +kernel
theorem page119 : allIn (lawful rank) 10 121856 = true := by decide +kernel
theorem page120 : allIn (lawful rank) 10 122880 = true := by decide +kernel
theorem page121 : allIn (lawful rank) 10 123904 = true := by decide +kernel
theorem page122 : allIn (lawful rank) 10 124928 = true := by decide +kernel
theorem page123 : allIn (lawful rank) 10 125952 = true := by decide +kernel
theorem page124 : allIn (lawful rank) 10 126976 = true := by decide +kernel
theorem page125 : allIn (lawful rank) 10 128000 = true := by decide +kernel
theorem page126 : allIn (lawful rank) 10 129024 = true := by decide +kernel
theorem page127 : allIn (lawful rank) 10 130048 = true := by decide +kernel

theorem bank7 : allIn (lawful rank) 14 114688 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page112 page113) (allIn_merge page114 page115)) (allIn_merge (allIn_merge page116 page117) (allIn_merge page118 page119))) (allIn_merge (allIn_merge (allIn_merge page120 page121) (allIn_merge page122 page123)) (allIn_merge (allIn_merge page124 page125) (allIn_merge page126 page127))))

#print axioms page112
#print axioms page113
#print axioms page114
#print axioms page115
#print axioms page116
#print axioms page117
#print axioms page118
#print axioms page119
#print axioms page120
#print axioms page121
#print axioms page122
#print axioms page123
#print axioms page124
#print axioms page125
#print axioms page126
#print axioms page127
#print axioms bank7
end W51.ShieldPages
