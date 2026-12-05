import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page160 : allIn (lawful rank) 10 163840 = true := by decide +kernel
theorem page161 : allIn (lawful rank) 10 164864 = true := by decide +kernel
theorem page162 : allIn (lawful rank) 10 165888 = true := by decide +kernel
theorem page163 : allIn (lawful rank) 10 166912 = true := by decide +kernel
theorem page164 : allIn (lawful rank) 10 167936 = true := by decide +kernel
theorem page165 : allIn (lawful rank) 10 168960 = true := by decide +kernel
theorem page166 : allIn (lawful rank) 10 169984 = true := by decide +kernel
theorem page167 : allIn (lawful rank) 10 171008 = true := by decide +kernel
theorem page168 : allIn (lawful rank) 10 172032 = true := by decide +kernel
theorem page169 : allIn (lawful rank) 10 173056 = true := by decide +kernel
theorem page170 : allIn (lawful rank) 10 174080 = true := by decide +kernel
theorem page171 : allIn (lawful rank) 10 175104 = true := by decide +kernel
theorem page172 : allIn (lawful rank) 10 176128 = true := by decide +kernel
theorem page173 : allIn (lawful rank) 10 177152 = true := by decide +kernel
theorem page174 : allIn (lawful rank) 10 178176 = true := by decide +kernel
theorem page175 : allIn (lawful rank) 10 179200 = true := by decide +kernel

theorem bank10 : allIn (lawful rank) 14 163840 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page160 page161) (allIn_merge page162 page163)) (allIn_merge (allIn_merge page164 page165) (allIn_merge page166 page167))) (allIn_merge (allIn_merge (allIn_merge page168 page169) (allIn_merge page170 page171)) (allIn_merge (allIn_merge page172 page173) (allIn_merge page174 page175))))

#print axioms page160
#print axioms page161
#print axioms page162
#print axioms page163
#print axioms page164
#print axioms page165
#print axioms page166
#print axioms page167
#print axioms page168
#print axioms page169
#print axioms page170
#print axioms page171
#print axioms page172
#print axioms page173
#print axioms page174
#print axioms page175
#print axioms bank10
end W51.ShieldPages
