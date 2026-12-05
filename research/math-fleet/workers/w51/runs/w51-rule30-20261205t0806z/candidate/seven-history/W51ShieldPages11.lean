import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page176 : allIn (lawful rank) 10 180224 = true := by decide +kernel
theorem page177 : allIn (lawful rank) 10 181248 = true := by decide +kernel
theorem page178 : allIn (lawful rank) 10 182272 = true := by decide +kernel
theorem page179 : allIn (lawful rank) 10 183296 = true := by decide +kernel
theorem page180 : allIn (lawful rank) 10 184320 = true := by decide +kernel
theorem page181 : allIn (lawful rank) 10 185344 = true := by decide +kernel
theorem page182 : allIn (lawful rank) 10 186368 = true := by decide +kernel
theorem page183 : allIn (lawful rank) 10 187392 = true := by decide +kernel
theorem page184 : allIn (lawful rank) 10 188416 = true := by decide +kernel
theorem page185 : allIn (lawful rank) 10 189440 = true := by decide +kernel
theorem page186 : allIn (lawful rank) 10 190464 = true := by decide +kernel
theorem page187 : allIn (lawful rank) 10 191488 = true := by decide +kernel
theorem page188 : allIn (lawful rank) 10 192512 = true := by decide +kernel
theorem page189 : allIn (lawful rank) 10 193536 = true := by decide +kernel
theorem page190 : allIn (lawful rank) 10 194560 = true := by decide +kernel
theorem page191 : allIn (lawful rank) 10 195584 = true := by decide +kernel

theorem bank11 : allIn (lawful rank) 14 180224 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page176 page177) (allIn_merge page178 page179)) (allIn_merge (allIn_merge page180 page181) (allIn_merge page182 page183))) (allIn_merge (allIn_merge (allIn_merge page184 page185) (allIn_merge page186 page187)) (allIn_merge (allIn_merge page188 page189) (allIn_merge page190 page191))))

#print axioms page176
#print axioms page177
#print axioms page178
#print axioms page179
#print axioms page180
#print axioms page181
#print axioms page182
#print axioms page183
#print axioms page184
#print axioms page185
#print axioms page186
#print axioms page187
#print axioms page188
#print axioms page189
#print axioms page190
#print axioms page191
#print axioms bank11
end W51.ShieldPages
