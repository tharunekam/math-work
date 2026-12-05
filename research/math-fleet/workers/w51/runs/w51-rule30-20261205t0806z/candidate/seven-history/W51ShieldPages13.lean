import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page208 : allIn (lawful rank) 10 212992 = true := by decide +kernel
theorem page209 : allIn (lawful rank) 10 214016 = true := by decide +kernel
theorem page210 : allIn (lawful rank) 10 215040 = true := by decide +kernel
theorem page211 : allIn (lawful rank) 10 216064 = true := by decide +kernel
theorem page212 : allIn (lawful rank) 10 217088 = true := by decide +kernel
theorem page213 : allIn (lawful rank) 10 218112 = true := by decide +kernel
theorem page214 : allIn (lawful rank) 10 219136 = true := by decide +kernel
theorem page215 : allIn (lawful rank) 10 220160 = true := by decide +kernel
theorem page216 : allIn (lawful rank) 10 221184 = true := by decide +kernel
theorem page217 : allIn (lawful rank) 10 222208 = true := by decide +kernel
theorem page218 : allIn (lawful rank) 10 223232 = true := by decide +kernel
theorem page219 : allIn (lawful rank) 10 224256 = true := by decide +kernel
theorem page220 : allIn (lawful rank) 10 225280 = true := by decide +kernel
theorem page221 : allIn (lawful rank) 10 226304 = true := by decide +kernel
theorem page222 : allIn (lawful rank) 10 227328 = true := by decide +kernel
theorem page223 : allIn (lawful rank) 10 228352 = true := by decide +kernel

theorem bank13 : allIn (lawful rank) 14 212992 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page208 page209) (allIn_merge page210 page211)) (allIn_merge (allIn_merge page212 page213) (allIn_merge page214 page215))) (allIn_merge (allIn_merge (allIn_merge page216 page217) (allIn_merge page218 page219)) (allIn_merge (allIn_merge page220 page221) (allIn_merge page222 page223))))

#print axioms page208
#print axioms page209
#print axioms page210
#print axioms page211
#print axioms page212
#print axioms page213
#print axioms page214
#print axioms page215
#print axioms page216
#print axioms page217
#print axioms page218
#print axioms page219
#print axioms page220
#print axioms page221
#print axioms page222
#print axioms page223
#print axioms bank13
end W51.ShieldPages
