import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page128 : allIn (lawful rank) 10 131072 = true := by decide +kernel
theorem page129 : allIn (lawful rank) 10 132096 = true := by decide +kernel
theorem page130 : allIn (lawful rank) 10 133120 = true := by decide +kernel
theorem page131 : allIn (lawful rank) 10 134144 = true := by decide +kernel
theorem page132 : allIn (lawful rank) 10 135168 = true := by decide +kernel
theorem page133 : allIn (lawful rank) 10 136192 = true := by decide +kernel
theorem page134 : allIn (lawful rank) 10 137216 = true := by decide +kernel
theorem page135 : allIn (lawful rank) 10 138240 = true := by decide +kernel
theorem page136 : allIn (lawful rank) 10 139264 = true := by decide +kernel
theorem page137 : allIn (lawful rank) 10 140288 = true := by decide +kernel
theorem page138 : allIn (lawful rank) 10 141312 = true := by decide +kernel
theorem page139 : allIn (lawful rank) 10 142336 = true := by decide +kernel
theorem page140 : allIn (lawful rank) 10 143360 = true := by decide +kernel
theorem page141 : allIn (lawful rank) 10 144384 = true := by decide +kernel
theorem page142 : allIn (lawful rank) 10 145408 = true := by decide +kernel
theorem page143 : allIn (lawful rank) 10 146432 = true := by decide +kernel

theorem bank8 : allIn (lawful rank) 14 131072 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page128 page129) (allIn_merge page130 page131)) (allIn_merge (allIn_merge page132 page133) (allIn_merge page134 page135))) (allIn_merge (allIn_merge (allIn_merge page136 page137) (allIn_merge page138 page139)) (allIn_merge (allIn_merge page140 page141) (allIn_merge page142 page143))))

#print axioms page128
#print axioms page129
#print axioms page130
#print axioms page131
#print axioms page132
#print axioms page133
#print axioms page134
#print axioms page135
#print axioms page136
#print axioms page137
#print axioms page138
#print axioms page139
#print axioms page140
#print axioms page141
#print axioms page142
#print axioms page143
#print axioms bank8
end W51.ShieldPages
