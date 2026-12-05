import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page80 : allIn (lawful rank) 10 81920 = true := by decide +kernel
theorem page81 : allIn (lawful rank) 10 82944 = true := by decide +kernel
theorem page82 : allIn (lawful rank) 10 83968 = true := by decide +kernel
theorem page83 : allIn (lawful rank) 10 84992 = true := by decide +kernel
theorem page84 : allIn (lawful rank) 10 86016 = true := by decide +kernel
theorem page85 : allIn (lawful rank) 10 87040 = true := by decide +kernel
theorem page86 : allIn (lawful rank) 10 88064 = true := by decide +kernel
theorem page87 : allIn (lawful rank) 10 89088 = true := by decide +kernel
theorem page88 : allIn (lawful rank) 10 90112 = true := by decide +kernel
theorem page89 : allIn (lawful rank) 10 91136 = true := by decide +kernel
theorem page90 : allIn (lawful rank) 10 92160 = true := by decide +kernel
theorem page91 : allIn (lawful rank) 10 93184 = true := by decide +kernel
theorem page92 : allIn (lawful rank) 10 94208 = true := by decide +kernel
theorem page93 : allIn (lawful rank) 10 95232 = true := by decide +kernel
theorem page94 : allIn (lawful rank) 10 96256 = true := by decide +kernel
theorem page95 : allIn (lawful rank) 10 97280 = true := by decide +kernel

theorem bank5 : allIn (lawful rank) 14 81920 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page80 page81) (allIn_merge page82 page83)) (allIn_merge (allIn_merge page84 page85) (allIn_merge page86 page87))) (allIn_merge (allIn_merge (allIn_merge page88 page89) (allIn_merge page90 page91)) (allIn_merge (allIn_merge page92 page93) (allIn_merge page94 page95))))

#print axioms page80
#print axioms page81
#print axioms page82
#print axioms page83
#print axioms page84
#print axioms page85
#print axioms page86
#print axioms page87
#print axioms page88
#print axioms page89
#print axioms page90
#print axioms page91
#print axioms page92
#print axioms page93
#print axioms page94
#print axioms page95
#print axioms bank5
end W51.ShieldPages
