import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page144 : allIn (lawful rank) 10 147456 = true := by decide +kernel
theorem page145 : allIn (lawful rank) 10 148480 = true := by decide +kernel
theorem page146 : allIn (lawful rank) 10 149504 = true := by decide +kernel
theorem page147 : allIn (lawful rank) 10 150528 = true := by decide +kernel
theorem page148 : allIn (lawful rank) 10 151552 = true := by decide +kernel
theorem page149 : allIn (lawful rank) 10 152576 = true := by decide +kernel
theorem page150 : allIn (lawful rank) 10 153600 = true := by decide +kernel
theorem page151 : allIn (lawful rank) 10 154624 = true := by decide +kernel
theorem page152 : allIn (lawful rank) 10 155648 = true := by decide +kernel
theorem page153 : allIn (lawful rank) 10 156672 = true := by decide +kernel
theorem page154 : allIn (lawful rank) 10 157696 = true := by decide +kernel
theorem page155 : allIn (lawful rank) 10 158720 = true := by decide +kernel
theorem page156 : allIn (lawful rank) 10 159744 = true := by decide +kernel
theorem page157 : allIn (lawful rank) 10 160768 = true := by decide +kernel
theorem page158 : allIn (lawful rank) 10 161792 = true := by decide +kernel
theorem page159 : allIn (lawful rank) 10 162816 = true := by decide +kernel

theorem bank9 : allIn (lawful rank) 14 147456 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page144 page145) (allIn_merge page146 page147)) (allIn_merge (allIn_merge page148 page149) (allIn_merge page150 page151))) (allIn_merge (allIn_merge (allIn_merge page152 page153) (allIn_merge page154 page155)) (allIn_merge (allIn_merge page156 page157) (allIn_merge page158 page159))))

#print axioms page144
#print axioms page145
#print axioms page146
#print axioms page147
#print axioms page148
#print axioms page149
#print axioms page150
#print axioms page151
#print axioms page152
#print axioms page153
#print axioms page154
#print axioms page155
#print axioms page156
#print axioms page157
#print axioms page158
#print axioms page159
#print axioms bank9
end W51.ShieldPages
