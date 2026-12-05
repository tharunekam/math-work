import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page192 : allIn (lawful rank) 10 196608 = true := by decide +kernel
theorem page193 : allIn (lawful rank) 10 197632 = true := by decide +kernel
theorem page194 : allIn (lawful rank) 10 198656 = true := by decide +kernel
theorem page195 : allIn (lawful rank) 10 199680 = true := by decide +kernel
theorem page196 : allIn (lawful rank) 10 200704 = true := by decide +kernel
theorem page197 : allIn (lawful rank) 10 201728 = true := by decide +kernel
theorem page198 : allIn (lawful rank) 10 202752 = true := by decide +kernel
theorem page199 : allIn (lawful rank) 10 203776 = true := by decide +kernel
theorem page200 : allIn (lawful rank) 10 204800 = true := by decide +kernel
theorem page201 : allIn (lawful rank) 10 205824 = true := by decide +kernel
theorem page202 : allIn (lawful rank) 10 206848 = true := by decide +kernel
theorem page203 : allIn (lawful rank) 10 207872 = true := by decide +kernel
theorem page204 : allIn (lawful rank) 10 208896 = true := by decide +kernel
theorem page205 : allIn (lawful rank) 10 209920 = true := by decide +kernel
theorem page206 : allIn (lawful rank) 10 210944 = true := by decide +kernel
theorem page207 : allIn (lawful rank) 10 211968 = true := by decide +kernel

theorem bank12 : allIn (lawful rank) 14 196608 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page192 page193) (allIn_merge page194 page195)) (allIn_merge (allIn_merge page196 page197) (allIn_merge page198 page199))) (allIn_merge (allIn_merge (allIn_merge page200 page201) (allIn_merge page202 page203)) (allIn_merge (allIn_merge page204 page205) (allIn_merge page206 page207))))

#print axioms page192
#print axioms page193
#print axioms page194
#print axioms page195
#print axioms page196
#print axioms page197
#print axioms page198
#print axioms page199
#print axioms page200
#print axioms page201
#print axioms page202
#print axioms page203
#print axioms page204
#print axioms page205
#print axioms page206
#print axioms page207
#print axioms bank12
end W51.ShieldPages
