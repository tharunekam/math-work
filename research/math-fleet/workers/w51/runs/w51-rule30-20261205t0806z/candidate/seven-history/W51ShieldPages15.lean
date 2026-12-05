import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page240 : allIn (lawful rank) 10 245760 = true := by decide +kernel
theorem page241 : allIn (lawful rank) 10 246784 = true := by decide +kernel
theorem page242 : allIn (lawful rank) 10 247808 = true := by decide +kernel
theorem page243 : allIn (lawful rank) 10 248832 = true := by decide +kernel
theorem page244 : allIn (lawful rank) 10 249856 = true := by decide +kernel
theorem page245 : allIn (lawful rank) 10 250880 = true := by decide +kernel
theorem page246 : allIn (lawful rank) 10 251904 = true := by decide +kernel
theorem page247 : allIn (lawful rank) 10 252928 = true := by decide +kernel
theorem page248 : allIn (lawful rank) 10 253952 = true := by decide +kernel
theorem page249 : allIn (lawful rank) 10 254976 = true := by decide +kernel
theorem page250 : allIn (lawful rank) 10 256000 = true := by decide +kernel
theorem page251 : allIn (lawful rank) 10 257024 = true := by decide +kernel
theorem page252 : allIn (lawful rank) 10 258048 = true := by decide +kernel
theorem page253 : allIn (lawful rank) 10 259072 = true := by decide +kernel
theorem page254 : allIn (lawful rank) 10 260096 = true := by decide +kernel
theorem page255 : allIn (lawful rank) 10 261120 = true := by decide +kernel

theorem bank15 : allIn (lawful rank) 14 245760 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page240 page241) (allIn_merge page242 page243)) (allIn_merge (allIn_merge page244 page245) (allIn_merge page246 page247))) (allIn_merge (allIn_merge (allIn_merge page248 page249) (allIn_merge page250 page251)) (allIn_merge (allIn_merge page252 page253) (allIn_merge page254 page255))))

#print axioms page240
#print axioms page241
#print axioms page242
#print axioms page243
#print axioms page244
#print axioms page245
#print axioms page246
#print axioms page247
#print axioms page248
#print axioms page249
#print axioms page250
#print axioms page251
#print axioms page252
#print axioms page253
#print axioms page254
#print axioms page255
#print axioms bank15
end W51.ShieldPages
