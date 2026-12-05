import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page64 : allIn (lawful rank) 10 65536 = true := by decide +kernel
theorem page65 : allIn (lawful rank) 10 66560 = true := by decide +kernel
theorem page66 : allIn (lawful rank) 10 67584 = true := by decide +kernel
theorem page67 : allIn (lawful rank) 10 68608 = true := by decide +kernel
theorem page68 : allIn (lawful rank) 10 69632 = true := by decide +kernel
theorem page69 : allIn (lawful rank) 10 70656 = true := by decide +kernel
theorem page70 : allIn (lawful rank) 10 71680 = true := by decide +kernel
theorem page71 : allIn (lawful rank) 10 72704 = true := by decide +kernel
theorem page72 : allIn (lawful rank) 10 73728 = true := by decide +kernel
theorem page73 : allIn (lawful rank) 10 74752 = true := by decide +kernel
theorem page74 : allIn (lawful rank) 10 75776 = true := by decide +kernel
theorem page75 : allIn (lawful rank) 10 76800 = true := by decide +kernel
theorem page76 : allIn (lawful rank) 10 77824 = true := by decide +kernel
theorem page77 : allIn (lawful rank) 10 78848 = true := by decide +kernel
theorem page78 : allIn (lawful rank) 10 79872 = true := by decide +kernel
theorem page79 : allIn (lawful rank) 10 80896 = true := by decide +kernel

theorem bank4 : allIn (lawful rank) 14 65536 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page64 page65) (allIn_merge page66 page67)) (allIn_merge (allIn_merge page68 page69) (allIn_merge page70 page71))) (allIn_merge (allIn_merge (allIn_merge page72 page73) (allIn_merge page74 page75)) (allIn_merge (allIn_merge page76 page77) (allIn_merge page78 page79))))

#print axioms page64
#print axioms page65
#print axioms page66
#print axioms page67
#print axioms page68
#print axioms page69
#print axioms page70
#print axioms page71
#print axioms page72
#print axioms page73
#print axioms page74
#print axioms page75
#print axioms page76
#print axioms page77
#print axioms page78
#print axioms page79
#print axioms bank4
end W51.ShieldPages
