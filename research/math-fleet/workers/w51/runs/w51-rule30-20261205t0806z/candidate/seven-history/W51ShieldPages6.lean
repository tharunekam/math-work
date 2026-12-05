import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page96 : allIn (lawful rank) 10 98304 = true := by decide +kernel
theorem page97 : allIn (lawful rank) 10 99328 = true := by decide +kernel
theorem page98 : allIn (lawful rank) 10 100352 = true := by decide +kernel
theorem page99 : allIn (lawful rank) 10 101376 = true := by decide +kernel
theorem page100 : allIn (lawful rank) 10 102400 = true := by decide +kernel
theorem page101 : allIn (lawful rank) 10 103424 = true := by decide +kernel
theorem page102 : allIn (lawful rank) 10 104448 = true := by decide +kernel
theorem page103 : allIn (lawful rank) 10 105472 = true := by decide +kernel
theorem page104 : allIn (lawful rank) 10 106496 = true := by decide +kernel
theorem page105 : allIn (lawful rank) 10 107520 = true := by decide +kernel
theorem page106 : allIn (lawful rank) 10 108544 = true := by decide +kernel
theorem page107 : allIn (lawful rank) 10 109568 = true := by decide +kernel
theorem page108 : allIn (lawful rank) 10 110592 = true := by decide +kernel
theorem page109 : allIn (lawful rank) 10 111616 = true := by decide +kernel
theorem page110 : allIn (lawful rank) 10 112640 = true := by decide +kernel
theorem page111 : allIn (lawful rank) 10 113664 = true := by decide +kernel

theorem bank6 : allIn (lawful rank) 14 98304 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page96 page97) (allIn_merge page98 page99)) (allIn_merge (allIn_merge page100 page101) (allIn_merge page102 page103))) (allIn_merge (allIn_merge (allIn_merge page104 page105) (allIn_merge page106 page107)) (allIn_merge (allIn_merge page108 page109) (allIn_merge page110 page111))))

#print axioms page96
#print axioms page97
#print axioms page98
#print axioms page99
#print axioms page100
#print axioms page101
#print axioms page102
#print axioms page103
#print axioms page104
#print axioms page105
#print axioms page106
#print axioms page107
#print axioms page108
#print axioms page109
#print axioms page110
#print axioms page111
#print axioms bank6
end W51.ShieldPages
