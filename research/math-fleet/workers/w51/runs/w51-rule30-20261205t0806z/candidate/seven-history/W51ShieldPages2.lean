import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page32 : allIn (lawful rank) 10 32768 = true := by decide +kernel
theorem page33 : allIn (lawful rank) 10 33792 = true := by decide +kernel
theorem page34 : allIn (lawful rank) 10 34816 = true := by decide +kernel
theorem page35 : allIn (lawful rank) 10 35840 = true := by decide +kernel
theorem page36 : allIn (lawful rank) 10 36864 = true := by decide +kernel
theorem page37 : allIn (lawful rank) 10 37888 = true := by decide +kernel
theorem page38 : allIn (lawful rank) 10 38912 = true := by decide +kernel
theorem page39 : allIn (lawful rank) 10 39936 = true := by decide +kernel
theorem page40 : allIn (lawful rank) 10 40960 = true := by decide +kernel
theorem page41 : allIn (lawful rank) 10 41984 = true := by decide +kernel
theorem page42 : allIn (lawful rank) 10 43008 = true := by decide +kernel
theorem page43 : allIn (lawful rank) 10 44032 = true := by decide +kernel
theorem page44 : allIn (lawful rank) 10 45056 = true := by decide +kernel
theorem page45 : allIn (lawful rank) 10 46080 = true := by decide +kernel
theorem page46 : allIn (lawful rank) 10 47104 = true := by decide +kernel
theorem page47 : allIn (lawful rank) 10 48128 = true := by decide +kernel

theorem bank2 : allIn (lawful rank) 14 32768 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page32 page33) (allIn_merge page34 page35)) (allIn_merge (allIn_merge page36 page37) (allIn_merge page38 page39))) (allIn_merge (allIn_merge (allIn_merge page40 page41) (allIn_merge page42 page43)) (allIn_merge (allIn_merge page44 page45) (allIn_merge page46 page47))))

#print axioms page32
#print axioms page33
#print axioms page34
#print axioms page35
#print axioms page36
#print axioms page37
#print axioms page38
#print axioms page39
#print axioms page40
#print axioms page41
#print axioms page42
#print axioms page43
#print axioms page44
#print axioms page45
#print axioms page46
#print axioms page47
#print axioms bank2
end W51.ShieldPages
