import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page48 : allIn (lawful rank) 10 49152 = true := by decide +kernel
theorem page49 : allIn (lawful rank) 10 50176 = true := by decide +kernel
theorem page50 : allIn (lawful rank) 10 51200 = true := by decide +kernel
theorem page51 : allIn (lawful rank) 10 52224 = true := by decide +kernel
theorem page52 : allIn (lawful rank) 10 53248 = true := by decide +kernel
theorem page53 : allIn (lawful rank) 10 54272 = true := by decide +kernel
theorem page54 : allIn (lawful rank) 10 55296 = true := by decide +kernel
theorem page55 : allIn (lawful rank) 10 56320 = true := by decide +kernel
theorem page56 : allIn (lawful rank) 10 57344 = true := by decide +kernel
theorem page57 : allIn (lawful rank) 10 58368 = true := by decide +kernel
theorem page58 : allIn (lawful rank) 10 59392 = true := by decide +kernel
theorem page59 : allIn (lawful rank) 10 60416 = true := by decide +kernel
theorem page60 : allIn (lawful rank) 10 61440 = true := by decide +kernel
theorem page61 : allIn (lawful rank) 10 62464 = true := by decide +kernel
theorem page62 : allIn (lawful rank) 10 63488 = true := by decide +kernel
theorem page63 : allIn (lawful rank) 10 64512 = true := by decide +kernel

theorem bank3 : allIn (lawful rank) 14 49152 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page48 page49) (allIn_merge page50 page51)) (allIn_merge (allIn_merge page52 page53) (allIn_merge page54 page55))) (allIn_merge (allIn_merge (allIn_merge page56 page57) (allIn_merge page58 page59)) (allIn_merge (allIn_merge page60 page61) (allIn_merge page62 page63))))

#print axioms page48
#print axioms page49
#print axioms page50
#print axioms page51
#print axioms page52
#print axioms page53
#print axioms page54
#print axioms page55
#print axioms page56
#print axioms page57
#print axioms page58
#print axioms page59
#print axioms page60
#print axioms page61
#print axioms page62
#print axioms page63
#print axioms bank3
end W51.ShieldPages
