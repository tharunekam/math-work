import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page224 : allIn (lawful rank) 10 229376 = true := by decide +kernel
theorem page225 : allIn (lawful rank) 10 230400 = true := by decide +kernel
theorem page226 : allIn (lawful rank) 10 231424 = true := by decide +kernel
theorem page227 : allIn (lawful rank) 10 232448 = true := by decide +kernel
theorem page228 : allIn (lawful rank) 10 233472 = true := by decide +kernel
theorem page229 : allIn (lawful rank) 10 234496 = true := by decide +kernel
theorem page230 : allIn (lawful rank) 10 235520 = true := by decide +kernel
theorem page231 : allIn (lawful rank) 10 236544 = true := by decide +kernel
theorem page232 : allIn (lawful rank) 10 237568 = true := by decide +kernel
theorem page233 : allIn (lawful rank) 10 238592 = true := by decide +kernel
theorem page234 : allIn (lawful rank) 10 239616 = true := by decide +kernel
theorem page235 : allIn (lawful rank) 10 240640 = true := by decide +kernel
theorem page236 : allIn (lawful rank) 10 241664 = true := by decide +kernel
theorem page237 : allIn (lawful rank) 10 242688 = true := by decide +kernel
theorem page238 : allIn (lawful rank) 10 243712 = true := by decide +kernel
theorem page239 : allIn (lawful rank) 10 244736 = true := by decide +kernel

theorem bank14 : allIn (lawful rank) 14 229376 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page224 page225) (allIn_merge page226 page227)) (allIn_merge (allIn_merge page228 page229) (allIn_merge page230 page231))) (allIn_merge (allIn_merge (allIn_merge page232 page233) (allIn_merge page234 page235)) (allIn_merge (allIn_merge page236 page237) (allIn_merge page238 page239))))

#print axioms page224
#print axioms page225
#print axioms page226
#print axioms page227
#print axioms page228
#print axioms page229
#print axioms page230
#print axioms page231
#print axioms page232
#print axioms page233
#print axioms page234
#print axioms page235
#print axioms page236
#print axioms page237
#print axioms page238
#print axioms page239
#print axioms bank14
end W51.ShieldPages
